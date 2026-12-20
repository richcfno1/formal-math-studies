# An exact two-color theorem for the generalized triangle

A copy of $F_5$ has edges $abc,abd,cdx$ on distinct vertices. [Conjecture 23](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p18/pdf/#page=22) concerns families of $p$ triple systems avoiding a copy with exactly two colors. The full star repeated in each color is admissible, since the three edges have empty intersection. At $n=9,p=4$ this gives $112$ copies of triples, counted with color, exceeding the proposed bound $108$.

For the sharp results restrict to two colors. Write $M$ for the total number of colored edges and $D$ for the number of triples in both colors. Any $F_5$ has at least one missing edge or three edges of weight one.

1. Take a doubled triple $E=abc$. For each vertex $x\in E$ consider the row of weights on $E-x+u$ and on $xuv$, with $u,v$ outside $E$. These two entries conflict whenever the outside vertex of the former lies in the latter. For fixed $uv$ at most one row can use $xuv$.
2. With five vertices an occupied $xuv$ leaves its row weight at most two, the other rows at most four. Including $E$ gives at most twelve, with equality only for a doubled star. If no $xuv$ occurs, the remaining six triples partition as $\{bcd,acd,abe\}$ and $\{bce,ace,abd\}$, each of weight at most four.
3. With six vertices every row weighs at most six. If the outside triple is present, a row over four needs all three $xuv$ entries positive, possible only once. This gives $M\le18$. Otherwise $M\le20$. Equality needs three pure doubled rows, at most one of the $xuv$ type. Absence of this type would give the first doubled copy in step 2. Hence the outcome is a doubled star. With no double, equality at twenty needs all weights one.
4. On seven vertices deletion averaging gives $M\le35$. At equality every six-set is optimal. A doubled triple would make every triple have even weight, since any pair of triples fits in a six-set. This contradicts odd total. If $M<35$, then $D\le17$, proving $17M+D\le17\binom n3$ at seven. Deletion averaging proves the same inequality for all $n\ge7$.
5. If all triples have weight one, their colors agree across single-vertex exchanges by completing each overlapping pair to an $F_5$. For $p>2$ average over color pairs. At orders five and six the star in every color is optimal, and equal pair sums force equal class sizes. This rules out the one-color case of order six.

The large-order bound of the conjecture for $p\ge3$ is undecided here. See the [technical note](main.md).
