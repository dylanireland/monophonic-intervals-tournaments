# Strong tournaments split into two interval sets, and hull sets of bipartite tournaments

By Dylan Ireland, December 2026. Not peer reviewed. Corrections are welcome: please open an issue.

The paper is on Hexagon: [hexagon:2612.07616](https://hexagonmath.org/2612.07616).

In a tournament every player plays every other player once, and there are no draws. Look at a chain of players in which
each one beat the next one. The chain is called minimal if there is no shortcut: nobody in it beat a later player of the
chain, except the next one. A set of players covers everybody who is in the set or on a minimal chain between two players
of the set. How many players do we need to cover everybody?

In November 2026 J. Araújo, A. K. Maia, T. Marcilon, N. Nisse and R. Sampaio asked whether half of the players, rounded
down, are always enough [1]. They asked this for tournaments with at least four players in which a chain leads from every
player to every other one. The paper in this repository, [paper.tex](paper.tex), proves that the answer is yes, and it
proves more: the players can always be divided into two sets that both cover everybody. The paper also shows that fewer
than half of the players are not enough in general, whatever the number of players is.

## Six players

Six players have the numbers 1 to 6. The smaller number wins, with two exceptions: 4 beat 1, and 6 beat 4.

- The players 1, 4 and 6 cover everybody, with the chains 1, 2, 4 and 1, 3, 4 and 4, 5, 6.
- The other three players, 2, 3 and 5, cover everybody as well, with the single chain 5, 6, 4, 1, 2.
- Two players are never enough. Player 2 is inside only one minimal chain, which is 1, 2, 4. So a set that covers player 2
  contains player 2, or it contains 1 and 4. It is the same with player 3 and the chain 1, 3, 4, and with player 5 and the
  chain 4, 5, 6. No two players satisfy all three conditions.

## The results

Let n be the number of players.

1. If n is at least 4, then the players can be divided into two sets such that each of them covers everybody. One of the two
   sets has at most half of the players, so half of the players, rounded down, are enough.
2. Every single player belongs to a set that covers everybody and has at most half of the players, rounded up.
3. For every n from 4 on there is a tournament in which neither of the two numbers can be made smaller.
4. Now let two teams play against each other: every player of one team plays every player of the other team, and there are
   no games inside a team. This time we may repeat the step: the players who are covered join the set, and we look again.
   How many players do we need at the beginning to reach everybody in the end? Let F be the set of the players who won all
   their games or lost all their games. The answer is
   - 2, if F is empty,
   - the number of players in F, if F contains everybody, or if some player won all games and somebody in the same team lost
     all games,
   - one more than the number of players in F in all other cases.

   Araújo and coauthors had left it open how hard it is to compute this number. If the teams do not play all these games, then
   it is hard (NP-complete), according to a proof in the public collection [3].

## The idea of the first proof

Take players away, not more than necessary, until there are two among the others with no chain from one to the other. What
is left falls into groups in a row, and everybody in an earlier group beat everybody in all later groups. Everybody who was
taken away beat somebody in the first group and lost to somebody in the last group. So a chain leads from any player in the
last group, through the one who was taken away, to any player in the first group. A shortest such chain is minimal, because
all games between the first and the last group were won by the first group. Hence one player from the first group and one
from the last group cover all who were taken away.

Now divide the first group into two sets that both cover this group, and do the same with the last group. (These are
smaller tournaments, so we may assume that we know how to do it.) Join each part of the first group with a part of the last
group. Both of the new sets cover the first group, the last group and everybody who was taken away. The players who were
taken away and those in the middle groups can be added to the two sets in such a way that the middle groups are covered, too.
A group with one or three players cannot be divided like this. It needs an extra argument, and this leads to a short list
of small cases.

## Check it

    python3 verify.py

This needs Python 3.8 or later and no other packages, and it takes a few seconds. The last line has to be CONFIRMED. The
program knows only the rules above. It tries all tournaments of the first kind with up to 7 players and all matches of two
teams with up to 7 players together, and it checks the examples that cannot be improved for up to 14 players.

    python3 second_check.py

This takes about ten seconds and shares no code with the first program. It carries out the proofs step by step: it builds the
sets and the chains that the proofs name, for small tournaments and for random ones with up to 60 players, and tests every
chain with the rules. Both programs run on GitHub after every change.

The third program, [larger_orders.cpp](larger_orders.cpp), was used for the numbers of the next section. It needs a list of
tournaments from the package [nauty](https://pallini.di.uniroma1.it/). It also found a division into two sets for all
tournaments of the first kind with 4 to 10 players. That the statements hold for every number of players rests on the proofs,
which do not use the programs.

## What stays open

If only shortest chains count, then half of the players, rounded down, are sometimes not enough. A computer search for
tournaments of the first kind gave these numbers:

| players | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| tournaments | 1 | 6 | 35 | 353 | 6008 | 178133 | 9355949 |
| that need half of the players, rounded down | 1 | 6 | 4 | 41 | 9 | 145 | 18 |
| that need more than half if only shortest chains count | 0 | 2 | 0 | 1 | 0 | 0 | 0 |

(Tournaments that differ only by the names of the players count once. The row about half of the players counts all minimal
chains.) Is half
of the players, rounded down, always enough for shortest chains from 8 players on?

## Earlier work

- J. Araújo, A. K. Maia, T. Marcilon, N. Nisse and R. Sampaio [1] introduced these sets and asked the questions. They found
  the examples that need half of the players if n is a multiple of 4, and they proved that it is NP-complete to decide
  whether two players are enough. I. C. Capozzoli, Y. S. Couto and E. Junchaya [2] have the same examples for chains of
  three players.
- The public collection [3] contains proofs for two other questions of [1]. It says that the case of two teams in which
  everybody plays against everybody of the other team remains open.

How the work was made is stated in the Acknowledgments of the paper.

## References

1. J. Araújo, A. K. Maia, T. Marcilon, N. Nisse and R. M. Sampaio, [The monophonic directed
   convexities](https://arxiv.org/abs/2611.14191v1), preprint, 10 November 2026. Question 12 and Section 7.
2. I. C. Capozzoli, Y. S. Couto and E. Junchaya, [Interval number for tournaments in
   P3-convexity](https://arxiv.org/abs/2609.22640v1), preprint, 18 September 2026. Section 4.1.
3. [open-math-results](https://github.com/kolinhuang0427/open-math-results), public collection of proofs by the GitHub user
   kolinhuang0427, folders araujo-2611.14191-bipartite-hull and araujo-2611.14191-strong-monophonic-interval, 28 November
   2026.

The paper has the full list of references.

## License and citation

Programs: MIT License. Paper and text: CC BY 4.0. See [LICENSE](LICENSE) and
[LICENSE-TEXT.md](LICENSE-TEXT.md). To cite this work, use [CITATION.cff](CITATION.cff) or the "Cite this
repository" button on GitHub.
