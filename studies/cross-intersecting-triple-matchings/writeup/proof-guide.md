# A sharp obstruction on nine points

Let each class be a matching of at least two $k$-sets and let blocks from distinct classes always meet. Each class has size at most $k$, since any block of a different class must meet all its blocks.

For $k=3$ take the four partitions of the nine points $(i,j)\in\mathbb F_3^2$ into fibers of $i$, $j$, $j-i$, and $j+i$. Two lines from different partitions meet in a unique point. The score is $4\cdot3\cdot2=24>\binom63=20$, refuting the [conjecture immediately after equation (2.1)](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i2p47/pdf/#page=5).

Here is why the exception is unique.

1. If all classes are pairs, choose a random ordering of the support. The event that one block of a class entirely precedes the other has probability $2/\binom{2k}{k}$. Two such events are incompatible by cross-intersection, hence the score is at most $\binom{2k}{k}$. This handles all $k=2$ cases too. The pairs of complementary $k$-sets on $2k$ points attain this bound.
2. Use a three-block class as the rows of an array. Every other block is a transversal. If just one class has three blocks, use two blocks of another class as columns 0 and 1. The remaining blocks are distinct words of length three containing 0 and 1, at most twelve possibilities. Hence the score is at most $6+2+12=20$.
3. If two classes have size three, take them as rows and columns. Every remaining block is a permutation of the three symbols. For $r$ remaining classes with $b$ blocks in total, the score equals $12+4b-6r$, since $d(d-1)=4d-6$ for $d=2,3$. The inequalities $b\le6$ and $b\le3r$ imply that exceeding 20 requires $r=2,b=6$.
4. Each word in $\{012,120,201\}$ agrees somewhere with each word in $\{021,210,102\}$. A class of three disjoint transversals must be one whole group. This forces the four parallel classes of the displayed affine plane.

The [technical note](main.md) gives full details.
