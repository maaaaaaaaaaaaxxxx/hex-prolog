%% ============================================================================
%% HEX GAME — Prolog (Optimized, Robust)
%% Board NxN (N=6..11), MinMax + Alpha-Beta
%% Board = assoc (AVL tree) for O(log n) access
%% ============================================================================
:- module(hex_game, [
    start_server/1,
    new_game/3,
    make_move/4,
    ai_move/3,
    check_winner/3,
    get_board/1
]).

:- use_module(library(http/thread_httpd)).
:- use_module(library(http/http_dispatch)).
:- use_module(library(http/http_json)).
:- use_module(library(http/http_cors)).
:- use_module(library(http/json)).
:- use_module(library(http/json_convert)).
:- use_module(library(readutil)).
:- use_module(library(assoc)).
:- use_module(library(lists)).
:- use_module(library(apply)).

:- dynamic game_state/1.
:- dynamic serve_dir/1.

%% ============================================================================
%% Board — assoc: Key = R-C, Value = empty | red | blue
%% ============================================================================

create_board(Size, Board) :-
    S is integer(Size),
    findall(R-C-empty,
        (between(1, S, R), between(1, S, C)),
        Triples),
    triples_to_assoc(Triples, Board).

triples_to_assoc(Triples, Assoc) :-
    maplist([R-C-V, (R-C)-V]>>true, Triples, Pairs),
    list_to_assoc(Pairs, Assoc).

get_cell(Board, R, C, P) :-
    (get_assoc(R-C, Board, P) -> true ; P = empty).

set_cell(Board, R, C, Player, NewBoard) :-
    put_assoc(R-C, Board, Player, NewBoard).

empty_cells(Board, Size, Empties) :-
    S is integer(Size),
    findall(R-C,
        (between(1, S, R), between(1, S, C), get_assoc(R-C, Board, empty)),
        Empties).

%% ============================================================================
%% Hex Neighbours
%% ============================================================================

hex_neighbors(R, C, Size, Nbrs) :-
    S is integer(Size),
    findall(NR-NC, (
        member(DR-DC, [(-1)-0, (-1)-1, 0-(-1), 0-1, 1-(-1), 1-0]),
        NR is R + DR, NC is C + DC,
        NR >= 1, NR =< S, NC >= 1, NC =< S
    ), Nbrs).

%% ============================================================================
%% Win Detection — BFS (simple list-based visited)
%% ============================================================================

check_winner(Board, Size, Winner) :-
    S is integer(Size),
    (   red_wins(Board, S) -> Winner = red
    ;   blue_wins(Board, S) -> Winner = blue
    ;   Winner = none
    ).

red_wins(Board, Size) :-
    findall(1-C,
        (between(1, Size, C), get_assoc(1-C, Board, red)),
        Starts),
    Starts \= [],
    bfs(Starts, Board, Size, red, Visited),
    member(Size-_, Visited), !.

blue_wins(Board, Size) :-
    findall(R-1,
        (between(1, Size, R), get_assoc(R-1, Board, blue)),
        Starts),
    Starts \= [],
    bfs(Starts, Board, Size, blue, Visited),
    member(_-Size, Visited), !.

%% BFS: Queue = list, Visited = plain list (small boards, fast enough)
bfs(Starts, Board, Size, Player, Visited) :-
    bfs_loop(Starts, Board, Size, Player, Starts, Visited).

bfs_loop([], _Board, _Size, _Player, Vis, Vis).
bfs_loop([R-C|Rest], Board, Size, Player, Vis, FinalVis) :-
    hex_neighbors(R, C, Size, Nbrs),
    include({Board, Player, Vis}/[NR-NC]>>(
        get_assoc(NR-NC, Board, Player),
        \+ memberchk(NR-NC, Vis)
    ), Nbrs, New),
    append(New, Vis, Vis2),
    append(Rest, New, Queue2),
    bfs_loop(Queue2, Board, Size, Player, Vis2, FinalVis).

%% ============================================================================
%% Evaluation — Dijkstra shortest path
%% ============================================================================

evaluate(Board, Size, Score) :-
    S is integer(Size),
    red_dist(Board, S, RD),
    blue_dist(Board, S, BD),
    (   RD =:= 0 -> Score = 10000
    ;   BD =:= 0 -> Score = -10000
    ;   Score is BD - RD
    ), !.
evaluate(_Board, _Size, 0).  %% fallback: if something fails, return 0

red_dist(Board, Size, Dist) :-
    findall(d(Cost,1,C), (
        between(1, Size, C), get_assoc(1-C, Board, P),
        (P = red -> Cost = 0 ; P = empty -> Cost = 1 ; fail)
    ), Starts),
    (   Starts = [] -> Dist = 999
    ;   msort(Starts, Sorted),
        empty_assoc(Vis),
        dijkstra(Sorted, Board, Size, red, Vis, DM),
        findall(D, (between(1, Size, C2), get_assoc(Size-C2, DM, D)), Ds),
        (Ds = [] -> Dist = 999 ; min_list(Ds, Dist))
    ).

blue_dist(Board, Size, Dist) :-
    findall(d(Cost,R,1), (
        between(1, Size, R), get_assoc(R-1, Board, P),
        (P = blue -> Cost = 0 ; P = empty -> Cost = 1 ; fail)
    ), Starts),
    (   Starts = [] -> Dist = 999
    ;   msort(Starts, Sorted),
        empty_assoc(Vis),
        dijkstra(Sorted, Board, Size, blue, Vis, DM),
        findall(D, (between(1, Size, R2), get_assoc(R2-Size, DM, D)), Ds),
        (Ds = [] -> Dist = 999 ; min_list(Ds, Dist))
    ).

%% Dijkstra with assoc visited
dijkstra([], _Board, _Size, _Player, DM, DM).
dijkstra([d(Cost,R,C)|Rest], Board, Size, Player, Vis, DM) :-
    (   get_assoc(R-C, Vis, _)
    ->  dijkstra(Rest, Board, Size, Player, Vis, DM)
    ;   put_assoc(R-C, Vis, Cost, Vis2),
        hex_neighbors(R, C, Size, Nbrs),
        findall(d(NC,NR,NCol), (
            member(NR-NCol, Nbrs),
            \+ get_assoc(NR-NCol, Vis, _),
            get_assoc(NR-NCol, Board, NP),
            (NP = Player -> NC = Cost ; NP = empty -> NC is Cost + 1 ; fail)
        ), NewEs),
        append(Rest, NewEs, Comb),
        msort(Comb, Sorted),
        dijkstra(Sorted, Board, Size, Player, Vis2, DM)
    ).

%% ============================================================================
%% MinMax with Alpha-Beta
%% ============================================================================

minimax(Board, Size, 0, _IsMax, _Alpha, _Beta, Score, none) :- !,
    evaluate(Board, Size, Score).
minimax(Board, Size, _D, _IsMax, _Alpha, _Beta, Score, none) :-
    check_winner(Board, Size, W), W \= none, !,
    (W = red -> Score = 10000 ; Score = -10000).
minimax(Board, Size, Depth, true, Alpha, Beta, BestScore, BestMove) :-
    empty_cells(Board, Size, Empties),
    (   Empties = []
    ->  evaluate(Board, Size, BestScore), BestMove = none
    ;   order_moves(Empties, Size, red, Moves),
        maximize(Moves, Board, Size, Depth, Alpha, Beta, -99999, none, BestScore, BestMove)
    ).
minimax(Board, Size, Depth, false, Alpha, Beta, BestScore, BestMove) :-
    empty_cells(Board, Size, Empties),
    (   Empties = []
    ->  evaluate(Board, Size, BestScore), BestMove = none
    ;   order_moves(Empties, Size, blue, Moves),
        minimize(Moves, Board, Size, Depth, Alpha, Beta, 99999, none, BestScore, BestMove)
    ).

%% ============================================================================
%% Move ordering — CHEAP: center distance + direction bonus. O(1) per move.
%% Critical: old version ran full Dijkstra per candidate → hung on any board.
%% ============================================================================

order_moves(Empties, Size, Player, TopMoves) :-
    S is integer(Size),
    Mid is S / 2 + 0.5,
    maplist(score_move(Mid, S, Player), Empties, Scored),
    msort(Scored, Sorted),
    pairs_values(Sorted, All),
    take_n(12, All, TopMoves).

score_move(Mid, Size, Player, R-C, Score-(R-C)) :-
    Dist is abs(R - Mid) + abs(C - Mid),
    (Player = red -> Bonus is min(R - 1, Size - R)
    ;                Bonus is min(C - 1, Size - C)),
    Score is Dist + Bonus.

take_n(_, [], []) :- !.
take_n(0, _, []) :- !.
take_n(N, [H|T], [H|R]) :- N > 0, N1 is N - 1, take_n(N1, T, R).

%% Alpha-Beta maximize
maximize([], _B, _S, _D, _A, _Bt, Best, BMove, Best, BMove).
maximize([R-C|Rest], Board, Size, Depth, Alpha, Beta, CurBest, CurMove, BestS, BestM) :-
    set_cell(Board, R, C, red, NB),
    D1 is Depth - 1,
    minimax(NB, Size, D1, false, Alpha, Beta, Score, _CM),
    (Score > CurBest -> NB2 = Score, NM = move(R,C) ; NB2 = CurBest, NM = CurMove),
    NA is max(Alpha, NB2),
    (   NA >= Beta
    ->  BestS = NB2, BestM = NM
    ;   maximize(Rest, Board, Size, Depth, NA, Beta, NB2, NM, BestS, BestM)
    ).

%% Alpha-Beta minimize
minimize([], _B, _S, _D, _A, _Bt, Best, BMove, Best, BMove).
minimize([R-C|Rest], Board, Size, Depth, Alpha, Beta, CurBest, CurMove, BestS, BestM) :-
    set_cell(Board, R, C, blue, NB),
    D1 is Depth - 1,
    minimax(NB, Size, D1, true, Alpha, Beta, Score, _CM),
    (Score < CurBest -> NB2 = Score, NM = move(R,C) ; NB2 = CurBest, NM = CurMove),
    NBeta is min(Beta, NB2),
    (   NBeta =< Alpha
    ->  BestS = NB2, BestM = NM
    ;   minimize(Rest, Board, Size, Depth, Alpha, NBeta, NB2, NM, BestS, BestM)
    ).

%% ============================================================================
%% Game API
%% ============================================================================

new_game(Size, Mode, Depth) :-
    S is integer(Size), D is integer(Depth),
    S >= 6, S =< 11,
    member(Mode, [hvh, hvai, aivai]),
    D >= 1, D =< 8,
    create_board(S, Board),
    retractall(game_state(_)),
    assert(game_state(state(Board, S, red, Mode, D, none))).

make_move(Row, Col, Result, Winner) :-
    game_state(state(Board, Size, Player, Mode, Depth, none)),
    R is integer(Row), C is integer(Col),
    get_cell(Board, R, C, empty), !,
    set_cell(Board, R, C, Player, NewBoard),
    check_winner(NewBoard, Size, W),
    next_player(Player, NextPlayer),
    (W \= none -> Winner = W, GO = W ; Winner = none, GO = none),
    retractall(game_state(_)),
    assert(game_state(state(NewBoard, Size, NextPlayer, Mode, Depth, GO))),
    Result = ok.
make_move(_, _, invalid, none).

ai_move(Row, Col, Winner) :-
    game_state(state(Board, Size, Player, Mode, Depth, none)),
    (Player = red -> IsMax = true ; IsMax = false),
    format("AI thinking (depth=~w, size=~w, player=~w)...~n", [Depth, Size, Player]),
    minimax(Board, Size, Depth, IsMax, -99999, 99999, _Score, BestMove),
    format("AI chose: ~w~n", [BestMove]),
    BestMove = move(Row, Col),
    set_cell(Board, Row, Col, Player, NewBoard),
    check_winner(NewBoard, Size, W),
    next_player(Player, NextPlayer),
    (W \= none -> Winner = W, GO = W ; Winner = none, GO = none),
    retractall(game_state(_)),
    assert(game_state(state(NewBoard, Size, NextPlayer, Mode, Depth, GO))).

get_board(BoardJSON) :-
    game_state(state(Board, Size, Player, Mode, Depth, GameOver)),
    board_to_json(Board, Size, Cells),
    BoardJSON = json([
        size=Size, current_player=Player, mode=Mode,
        depth=Depth, game_over=GameOver, cells=Cells
    ]).

next_player(red, blue).
next_player(blue, red).

board_to_json(Board, Size, JSON) :-
    findall(json([row=R, col=C, player=P]),
        (between(1, Size, R), between(1, Size, C), get_assoc(R-C, Board, P)),
        JSON).

%% ============================================================================
%% HTTP Server
%% ============================================================================

:- prolog_load_context(directory, Dir),
   retractall(serve_dir(_)),
   assert(serve_dir(Dir)).

:- http_handler('/api/new_game', handle_new_game, [method(post)]).
:- http_handler('/api/move',     handle_move,     [method(post)]).
:- http_handler('/api/ai_move',  handle_ai_move,  [method(post)]).
:- http_handler('/api/board',    handle_board,     [method(get)]).
:- http_handler('/api/surrender',handle_surrender, [method(post)]).
:- http_handler('/',             handle_index,     [prefix]).

start_server(Port) :-
    serve_dir(Dir),
    format("~n=== Hex Game Server ===~n"),
    format("Directory: ~w~n", [Dir]),
    format("Open http://localhost:~w/~n~n", [Port]),
    http_server(http_dispatch, [port(Port)]).

handle_index(Request) :-
    member(path('/'), Request), !,
    serve_dir(Dir),
    atomic_list_concat([Dir, '/index.html'], FP),
    (   exists_file(FP)
    ->  read_file_to_string(FP, Html, []),
        format('Content-type: text/html; charset=utf-8~n~n'),
        write(Html)
    ;   format('Content-type: text/html~n~n'),
        format('<h1>index.html not found</h1><p>Expected in: ~w</p>~n', [Dir])
    ).
handle_index(_Request) :-
    format('Content-type: text/html~nStatus: 404~n~n'),
    format('<h1>404</h1>~n').

handle_new_game(Request) :-
    cors_enable(Request, [methods([post])]),
    http_read_json_dict(Request, Dict),
    atom_string(ModeAtom, Dict.mode),
    new_game(Dict.size, ModeAtom, Dict.depth),
    reply_json_dict(_{status: ok}).

handle_move(Request) :-
    cors_enable(Request, [methods([post])]),
    http_read_json_dict(Request, Dict),
    make_move(Dict.row, Dict.col, Result, Winner),
    reply_json_dict(_{status: Result, winner: Winner}).

handle_ai_move(Request) :-
    cors_enable(Request, [methods([post])]),
    (   ai_move(Row, Col, Winner)
    ->  reply_json_dict(_{row: Row, col: Col, winner: Winner})
    ;   reply_json_dict(_{error: "AI failed to find a move"})
    ).

handle_board(Request) :-
    cors_enable(Request, [methods([get])]),
    get_board(BoardJSON),
    reply_json(BoardJSON).

handle_surrender(Request) :-
    cors_enable(Request, [methods([post])]),
    game_state(state(Board, Size, Player, Mode, Depth, _Old)),
    next_player(Player, Winner),
    retractall(game_state(_)),
    assert(game_state(state(Board, Size, Player, Mode, Depth, Winner))),
    reply_json_dict(_{status: ok, winner: Winner}).

%% ============================================================================
%% Console display
%% ============================================================================

print_board(Board, Size) :-
    forall(between(1, Size, R), print_row(Board, Size, R)).

print_row(Board, Size, R) :-
    Indent is (R - 1) * 2,
    format(atom(Sp), '~*c', [Indent, 0' ]),
    write(Sp),
    forall(between(1, Size, C), print_cell(Board, R, C)),
    nl.

print_cell(Board, R, C) :-
    get_cell(Board, R, C, P),
    player_char(P, Ch),
    format(' ~w', [Ch]).

player_char(empty, '.').
player_char(red,   'R').
player_char(blue,  'B').
