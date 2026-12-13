# Binary coproducts and the finality of the diagonal

Let $K$ be a Segal type and fix an operation $S : K \times K \to K$.
Binary coproducts with these vertices give a left adjoint to the
diagonal. Conversely, the unit of any such transposing adjunction
gives coproduct injections into the same vertices.

This supplies the diagonal condition of
[HTT, Definition 5.5.8.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=524)
for the [binary colimit calculation](99xc-diagonal-fubini-colimit.rzk.md).
The adjunction and the recovery of the injections use only the Segal
structure on $K$ in the current universe. The finality argument also
uses function and extension extensionality. Inhabitation of $K$ is a
separate condition.

## From coproducts to a final diagonal

At $p=(x,y)$, first restrict an arrow $S(p) \to b$ along the two
injections. The [coproduct mapping property](99zi-products-and-coproducts.rzk.md)
makes this an equivalence. Pairing the two resulting arrows gives a
single arrow from $p$ to $(b,b)$ in the product type. When the arrow
out of $S(p)$ is the identity, the right unit laws recover the two
specified injections in their original order.

```rzk
#lang rzk-1

#section coproduct-diagonal

#variable K : U
#variable seg-K : is-segal K
#variable S : product K K → K
#variable i : (p : product K K) → hom K (first p) (S p)
#variable j : (p : product K K) → hom K (second p) (S p)
#variable coproducts : (p : product K K) →
  has-binary-coproduct-hom-mapping-property K seg-K (first p) (second p) (S p) (i p) (j p)

#def is-transposing-adj-binary-coproduct-diagonal uses (seg-K i j coproducts)
  : is-transposing-adj (product K K) K S (diagonal K)
  :=
    \ p b →
      let legs := product (hom K (first p) b) (hom K (second p) b) in
      let arrows := hom (product K K) p (diagonal K b) in
      equiv-comp (hom K (S p) b) legs arrows
        (restrict-to-binary-coproduct-legs K seg-K (first p) (second p) (S p) b (i p) (j p)
        , coproducts p b)
        (inv-equiv arrows legs (morphism-in-product-equiv-product-of-morphism K K p (diagonal K b)))

#def binary-coproduct-unit-components uses (seg-K coproducts)
  ( p : product K K)
  : let eta := transposing-unit-component (product K K) K S (diagonal K)
      is-transposing-adj-binary-coproduct-diagonal p in
    morphism-in-product-to-product-of-morphism K K p (diagonal K (S p)) eta = (i p , j p)
  :=
    path-product (hom K (first p) (S p)) (hom K (second p) (S p))
      (comp-is-segal K seg-K (first p) (S p) (S p) (i p) (id-hom K (S p))) (i p)
      (comp-is-segal K seg-K (second p) (S p) (S p) (j p) (id-hom K (S p))) (j p)
      (comp-id-is-segal K seg-K (first p) (S p) (i p))
      (comp-id-is-segal K seg-K (second p) (S p) (j p))

#def is-final-binary-diagonal-from-coproducts uses (seg-K S i j coproducts)
  ( funext : FunExt)
  ( extext : ExtExt)
  : is-final-functor K (product K K) (diagonal K)
  :=
    is-final-functor-right-transposing-adjoint funext extext
      (product K K) K seg-K S (diagonal K) is-transposing-adj-binary-coproduct-diagonal

#end coproduct-diagonal
```

For example, in the poset of natural numbers, the maximum provides
binary coproducts even though there is no final object. The
[right-adjoint criterion](10-fiberwise-kan-extensions.rzk.md) therefore
applies beyond the [final-point case](99xe-final-binary-diagonal.rzk.md).

## Recovering the injections from the unit

For each $p$, transpose the identity of $S(p)$ and project its two
coordinates. To see what precomposition with these arrows does, apply
the covariant Yoneda computation to each component of transposition.
For every $h : S(p) \to b$, the two composites are exactly the two
coordinates of the transpose of $h$.

```rzk
#section diagonal-unit-coproduct

#variable K : U
#variable seg-K : is-segal K
#variable S : product K K → K
#variable adj : is-transposing-adj (product K K) K S (diagonal K)
#variable p : product K K

#def restrict-to-diagonal-unit-is-transposition
  ( b : K)
  ( h : hom K (S p) b)
  : let eta := transposing-unit-component (product K K) K S (diagonal K) adj p in
    restrict-to-binary-coproduct-legs K seg-K (first p) (second p) (S p) b
      (\ t → first (eta t)) (\ t → second (eta t)) h =
    morphism-in-product-to-product-of-morphism K K p (diagonal K b) (first (adj p b) h)
  :=
    let components := \ (z : K) (f : hom K (S p) z) →
      morphism-in-product-to-product-of-morphism K K p (diagonal K z) (first (adj p z) f) in
    let at-id := components (S p) (id-hom K (S p)) in
    path-product (hom K (first p) b) (hom K (second p) b)
      (comp-is-segal K seg-K (first p) (S p) b (first at-id) h) (first (components b h))
      (comp-is-segal K seg-K (second p) (S p) b (second at-id) h) (second (components b h))
      (yon-evid-twice-pointwise K seg-K (S p) (hom K (first p))
        (is-covariant-representable-is-segal K seg-K (first p))
        (\ z f → first (components z f)) b h)
      (yon-evid-twice-pointwise K seg-K (S p) (hom K (second p))
        (is-covariant-representable-is-segal K seg-K (second p))
        (\ z f → second (components z f)) b h)

#def has-binary-coproduct-from-diagonal-unit
  : let eta := transposing-unit-component (product K K) K S (diagonal K) adj p in
    has-binary-coproduct-hom-mapping-property K seg-K (first p) (second p) (S p)
      (\ t → first (eta t)) (\ t → second (eta t))
  :=
    \ b →
      let eta := transposing-unit-component (product K K) K S (diagonal K) adj p in
      let legs := product (hom K (first p) b) (hom K (second p) b) in
      let comparison := equiv-comp (hom K (S p) b) (hom (product K K) p (diagonal K b)) legs
        (adj p b) (morphism-in-product-equiv-product-of-morphism K K p (diagonal K b)) in
      is-equiv-homotopy (hom K (S p) b) legs
        (restrict-to-binary-coproduct-legs K seg-K (first p) (second p) (S p) b
          (\ t → first (eta t)) (\ t → second (eta t)))
        (first comparison) (restrict-to-diagonal-unit-is-transposition b) (second comparison)

#end diagonal-unit-coproduct
```
