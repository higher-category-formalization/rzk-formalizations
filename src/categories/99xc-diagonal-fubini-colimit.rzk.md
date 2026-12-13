# Iterated colimits along a final diagonal

Let $H : K \times K \to C$ have values in a Segal type. For each $i$,
take the chosen colimit $D(i)$ of $j \mapsto H(i,j)$, then the chosen
colimit $z$ of $D$. If $k \mapsto (k,k)$ is final, the diagram
$k \mapsto H(k,k)$ has a colimit at this same $z$. Its leg at $k$
is the composite
$$
H(k,k) \longrightarrow D(k) \longrightarrow z.
$$

This is the diagonal step in
[HTT, Proposition 5.5.8.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=525)
(IAS edition, p. 507). We view $K \times K$ as the total type of the
constant family with fiber $K$ and retain the inner family and chosen
cocartesian lifts used by [Fubini](17-fubini-for-grothendieck-constructions.rzk.md).
[Final restriction](05-quillen-theorem-a.rzk.md) keeps the Fubini cocone's
vertex and selects its leg at $(k,k)$, so the original leg calculation
applies directly.

```rzk
#lang rzk-1

#section diagonal-fubini

#variables K C : U
#variable funext : FunExt
#variable extext : ExtExt
#variable seg-C : is-segal C
#variable inner : is-inner-family K (\ _ → K)
#variable lifts : has-cocartesian-lifts K (\ _ → K)
#variable base : (D : K → C) → colimit K C D
#variable fibers : (H : product K K → C) → (i : K) → colimit K C (\ j → H (i , j))
#variable final-d : is-final-functor K (product K K) (diagonal K)

#def diagonal-fubini-colimit uses (funext extext seg-C inner lifts base fibers final-d)
  ( H : product K K → C)
  : colimit K C (\ k → H (k , k))
  :=
    colimit-restriction-is-final extext K (product K K) C seg-C (diagonal K) H final-d
      (grothendieck-fubini-colimit K C (\ _ → K) funext extext seg-C inner lifts base fibers H)

#def diagonal-fubini-colimit-apex uses (funext extext seg-C inner lifts base fibers final-d)
  ( H : product K K → C)
  : first (first (diagonal-fubini-colimit H))
    = iterated-colimit K C (\ _ → K) base fibers H
  := refl

#def diagonal-fubini-colimit-leg uses (funext extext seg-C inner lifts base fibers final-d)
  ( H : product K K → C)
  ( k : K)
  : let D := diagram-of-fiber-colimits K C (\ _ → K) fibers H in
    let z := iterated-colimit K C (\ _ → K) base fibers H in
    comp-is-segal C seg-C (H (k , k)) (D k) z
      (\ s → second (first (fibers H k)) s k)
      (\ s → second (first (base D)) s k)
    =_{hom C (H (k , k)) z} (\ s → second (first (diagonal-fubini-colimit H)) s k)
  :=
    grothendieck-fubini-colimit-leg K C (\ _ → K) funext extext seg-C inner lifts base fibers H k k
```

## A binary operation on diagrams

For $F : K \to A$, $G : K \to B$ and $m : A \times B \to C$, use
$H(i,j) = m(F(i),G(j))$. This gives the two legs at the same index
for the pointwise diagram. Identifying the iterated colimit with the
result of applying $m$ to the two colimits would additionally require
preservation hypotheses, as in the application to products in
[HTT, Lemma 5.5.8.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=526).

```rzk
#variables A B : U
#variable F : K → A
#variable G : K → B
#variable m : product A B → C

#def paired-fubini-diagram uses (A B F G m)
  : product K K → C
  := \ (i , j) → m (F i , G j)

#def pointwise-binary-colimit uses (funext extext seg-C inner lifts base fibers final-d A B F G m)
  : colimit K C (\ k → m (F k , G k))
  := diagonal-fubini-colimit paired-fubini-diagram

#def pointwise-binary-colimit-leg uses (funext extext seg-C inner lifts base fibers final-d A B F G m)
  ( k : K)
  : let H := paired-fubini-diagram in
    let D := diagram-of-fiber-colimits K C (\ _ → K) fibers H in
    let z := iterated-colimit K C (\ _ → K) base fibers H in
    comp-is-segal C seg-C (m (F k , G k)) (D k) z
      (\ s → second (first (fibers H k)) s k)
      (\ s → second (first (base D)) s k)
    =_{hom C (m (F k , G k)) z} (\ s → second (first pointwise-binary-colimit) s k)
  := diagonal-fubini-colimit-leg paired-fubini-diagram k

#end diagonal-fubini
```
