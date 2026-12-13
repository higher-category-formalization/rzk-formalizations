# Constant diagrams over weakly contractible types

The first step in the proof of
[HTT, Lemma 5.5.8.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=526)
(IAS edition, p. 508) treats the nullary product. In a Segal type $C$,
the constant diagram at a final object $t$ is final in $K \to C$.
When $K$ is weakly contractible, its cocone with vertex $t$ and
identity legs is colimiting. In fact the cocone argument works for
every object of $C$.

For a contravariant family over the singleton, restriction along
$K \to 1$ first evaluates a section at the unique point and then
forms a constant function. The fiber there is discrete, so the second
map is an equivalence by [weak contractibility](05-quillen-theorem-a.rzk.md).
This generalises the [inner horn argument](81a-inner-horn-to-unit-cofinality.rzk.md)
without choosing a point of $K$.

```rzk
#lang rzk-1

#def is-final-to-unit-is-weakly-contractible
  ( funext : FunExt)
  ( K : U)
  ( weak : is-weakly-contractible K)
  : is-final-functor K Unit (to-unit K)
  :=
    \ P contra-P →
      is-equiv-comp ((b : Unit) → P b) (P unit) (K → P unit)
        (\ s → s unit) (is-equiv-evaluate-on-contractible-type funext Unit is-contr-Unit unit P)
        (constant K (P unit)) (weak (P unit)
          (is-discrete-fiber-is-contravariant Unit P contra-P unit))
```

A cocone from the singleton diagram at $x$ to $y$ is determined by
its leg at the unique point. Evaluation and the constant transformation
are inverse by computation. Under this representation the identity of
$x$ gives the universal cocone. Composing its leg with $f : x \to y$
gives $f$ by the Segal left unit law. Restriction preserves the vertex
and repeats the identity leg at every index.

```rzk
#def colimit-constant-unit
  ( extext : ExtExt)
  ( C : U)
  ( seg-C : is-segal C)
  ( x : C)
  : colimit Unit C (constant Unit C x)
  :=
    colimit-representing-element-family-cocone extext Unit C seg-C (constant Unit C x)
      ( x , \ y →
          let H := hom C x y in
          let L := family-cocone Unit C (constant Unit C x) y in
          let ev : L → H := \ a s → a s unit in
          (constant-nat-trans Unit C x y ,
            is-equiv-has-inverse H L (constant-nat-trans Unit C x y)
              (ev , ((\ _ → refl) , \ _ → refl))))

#def colimit-constant-is-weakly-contractible
  ( funext : FunExt)
  ( extext : ExtExt)
  ( K C : U)
  ( weak : is-weakly-contractible K)
  ( seg-C : is-segal C)
  ( x : C)
  : colimit K C (constant K C x)
  :=
    colimit-restriction-is-final extext K Unit C seg-C (to-unit K) (constant Unit C x)
      (is-final-to-unit-is-weakly-contractible funext K weak)
      (colimit-constant-unit extext C seg-C x)

#def nullary-product-colimit
  ( funext : FunExt)
  ( extext : ExtExt)
  ( K C : U)
  ( weak : is-weakly-contractible K)
  ( seg-C : is-segal C)
  ( t : C)
  ( final-t : is-final C t)
  : product
      (is-final (K → C) (constant K C t))
      (is-initial (cocone K C (constant K C t))
        (t , constant-nat-trans K C t t (id-hom C t)))
  :=
    ( is-final-constant-is-final funext K C t final-t
    , second (colimit-constant-is-weakly-contractible funext extext K C weak seg-C t))
```

## Examples

For the realised inner horn, the vertex reduces to $x$ and every
leg reduces to its identity.

```rzk
#def colimit-constant-realised-inner-horn-leg
  ( funext : FunExt)
  ( extext : ExtExt)
  ( C : U)
  ( seg-C : is-segal C)
  ( x : C)
  ( k : realised-inner-horn)
  : let L := colimit-constant-is-weakly-contractible funext extext realised-inner-horn C
      (is-weakly-contractible-realised-inner-horn funext) seg-C x in
    (\ s → second (first L) s k) =_{hom C x x} id-hom C x
  := refl
```

For the [empty index](81d-endpoint-join-units.rzk.md), every $y$ is
the vertex of a cocone. If the cocone at $t$ were initial, the induced
map to this cocone would give an arrow $t \to y$. For example, in
the two-element poset $0 < 1$ there is no arrow from the final object $1$
to the initial object $0$.

```rzk
#def empty-index-colimit-gives-arrow
  ( C : U)
  ( t y : C)
  ( initial-cocone : is-initial
      (cocone endpoint-join-empty C (constant endpoint-join-empty C t))
      (t , constant-nat-trans endpoint-join-empty C t t (id-hom C t)))
  : hom C t y
  :=
    let E := endpoint-join-empty in
    let leg : E → hom C t y := endpoint-join-cross-path-elim (hom C t y) in
    let target : cocone E C (constant E C t) := (y , \ s e → leg e s) in
    \ s → first (first (initial-cocone target) s)
```
