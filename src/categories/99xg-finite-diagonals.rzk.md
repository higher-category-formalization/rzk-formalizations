# Finality of finite diagonals

Suppose the binary diagonal of $K$ is final. Then the map
$k \mapsto (k,\ldots,k)$ into any positive finite power of $K$ is final.
This extends the [binary restriction argument](99xc-diagonal-fubini-colimit.rzk.md)
in [HTT, Proposition 5.5.8.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=525)
to right-associated products in the synthetic setting. We use the
[section test for finality](05-quillen-theorem-a.rzk.md) and function
extensionality. The recursion defining the powers takes values in
Rzk's current universe $U$. Only arity zero uses a chosen point of $K$.

## Positive arities

The [sequence index](79-sequential-inner-horn-attachments.rzk.md) $n$
counts the factors after the first. At zero the power is $K$ and its
diagonal is the identity. At the next index we prepend one copy of $K$.

```rzk
#lang rzk-1

#def positive-finite-power
  ( K : U)
  : sequence-index → U
  := rec-sequence-index U K (\ _ X → product K X)

#def positive-finite-diagonal
  ( K : U)
  : (n : sequence-index) → K → positive-finite-power K n
  := ind-sequence-index (\ n → K → positive-finite-power K n)
       (identity K) (\ _ d k → (k , d k))
```

Restriction along a composite first restricts to the intermediate
index and then along the first map. The second restriction uses the
pulled-back contravariant family.

```rzk
#def is-final-functor-comp
  ( A B C : U)
  ( f : A → B)
  ( g : B → C)
  ( final-f : is-final-functor A B f)
  ( final-g : is-final-functor B C g)
  : is-final-functor A C (\ a → g (f a))
  :=
    \ P contra-P →
      is-equiv-comp ((c : C) → P c) ((b : B) → P (g b)) ((a : A) → P (g (f a)))
        (restrict-sections B C g P) (final-g P contra-P)
        (restrict-sections A B f (\ b → P (g b)))
        (final-f (\ b → P (g b))
          (is-contravariant-substitution-is-contravariant C B P contra-P g))
```

If $d : K \to K^{n+1}$ is the preceding diagonal, the next one factors as
$$
K \xrightarrow{\Delta} K \times K
  \xrightarrow{\mathrm{id}_K \times d} K \times K^{n+1}.
$$
The second map is [final on each fiber over the first coordinate](18-cofinality-of-total-types.rzk.md)
by the induction hypothesis. Its composite with the binary diagonal
has the required coordinates by computation.

```rzk
#def is-final-positive-finite-diagonal
  ( funext : FunExt)
  ( K : U)
  ( final-d : is-final-functor K (product K K) (diagonal K))
  : (n : sequence-index) →
      is-final-functor K (positive-finite-power K n) (positive-finite-diagonal K n)
  :=
    ind-sequence-index
      (\ n → is-final-functor K (positive-finite-power K n) (positive-finite-diagonal K n))
      (\ P _ → is-equiv-identity ((k : K) → P k))
      (\ n final-n P contra-P →
        let X := positive-finite-power K n in
        let d := positive-finite-diagonal K n in
        is-final-functor-comp K (product K K) (product K X)
          (diagonal K) (total-map K (\ _ → K) (\ _ → X) (\ _ → d))
          final-d
          (is-final-total-map-from-fibers funext K (\ _ → K) (\ _ → X)
            (\ _ → d) (\ _ → final-n))
          P contra-P)
```

## Restricting a cocone

For a diagram on a positive finite power with values in a Segal type,
extension extensionality lets us test whether a given cocone is colimiting
after diagonal restriction. Its vertex stays fixed and the leg at $k$
is the original leg at $(k,\ldots,k)$.

```rzk
#def is-colimit-iff-restrict-positive-finite-diagonal
  ( funext : FunExt)
  ( extext : ExtExt)
  ( K C : U)
  ( seg-C : is-segal C)
  ( final-d : is-final-functor K (product K K) (diagonal K))
  ( n : sequence-index)
  ( H : positive-finite-power K n → C)
  ( c : cocone (positive-finite-power K n) C H)
  : iff
      ( is-initial (cocone (positive-finite-power K n) C H) c)
      ( is-initial (cocone K C (\ k → H (positive-finite-diagonal K n k)))
        (first c , \ t k → second c t (positive-finite-diagonal K n k)))
  :=
    is-colimit-iff-restrict-cocone-is-colimit-is-final extext
      K (positive-finite-power K n) C seg-C (positive-finite-diagonal K n) H
      (is-final-positive-finite-diagonal funext K final-d n) c
```

## Arity zero

The zeroth power is the singleton. A chosen point and the final binary
diagonal imply [weak contractibility](99xe-final-binary-diagonal.rzk.md),
which makes the [map to the singleton](99xd-nullary-product-colimit.rzk.md)
final.

```rzk
#def is-final-nullary-diagonal-from-inhabited-final-diagonal
  ( funext : FunExt)
  ( K : U)
  ( k₀ : K)
  ( final-d : is-final-functor K (product K K) (diagonal K))
  : is-final-functor K Unit (to-unit K)
  :=
    is-final-to-unit-is-weakly-contractible funext K
      (is-weakly-contractible-from-inhabited-final-diagonal funext K k₀ final-d)
```

## Examples

For the [empty type](81d-endpoint-join-units.rzk.md) $E$, the binary
diagonal is final by the comma criterion since $E \times E$ has no
points. If $E \to 1$ were final, the identity section of the constant
family with fiber $E$ over $E$ would extend to a section over $1$.
Evaluating this section would give a point of $E$.

```rzk
#def is-final-binary-diagonal-empty
  ( funext : FunExt)
  : let E := endpoint-join-empty in
    is-final-functor E (product E E) (diagonal E)
  :=
    let E := endpoint-join-empty in
    is-final-functor-weakly-contractible-comma-under funext E (product E E) (diagonal E)
      (\ p → endpoint-join-cross-path-elim
        (is-weakly-contractible (comma-under E (product E E) (diagonal E) p)) (first p))

#def final-nullary-diagonal-empty-gives-point
  ( final-empty : is-final-functor endpoint-join-empty Unit (to-unit endpoint-join-empty))
  : endpoint-join-empty
  :=
    let E := endpoint-join-empty in
    let disc-E : is-discrete E := \ x y →
      endpoint-join-cross-path-elim (is-equiv (x = y) (hom E x y) (hom-eq E x y)) x in
    let restriction := final-empty (\ _ → E) (is-contravariant-constant-is-discrete Unit E disc-E) in
    first (second restriction) (identity E) unit
```

On the [realised interval](81b-interval-endpoint-cofinality.rzk.md),
finality of the end inclusion gives the binary hypothesis. The diagonal
at index two computes to the usual triple.

```rzk
#def is-final-ternary-diagonal-realised-interval
  ( funext : FunExt)
  : let I := realised-interval in
    is-final-functor I (product I (product I I)) (\ i → (i , (i , i)))
  :=
    is-final-positive-finite-diagonal funext realised-interval
      (is-final-binary-diagonal-from-final-point funext
        realised-interval (realised-interval-point 1₂)
        (is-final-functor-realised-interval-end funext))
      (sequence-next (sequence-next sequence-zero))
```
