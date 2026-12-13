# Weak contractibility from a final binary diagonal

Let $K$ have a point $k_0$ and suppose its diagonal $K \to K \times K$
is final. For every discrete type $S$, evaluation at $k_0$ inverts the
constant-map function $S \to (K \to S)$. This proves the synthetic
counterpart of [HTT, Proposition 5.5.8.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=525)
using [weak contractibility against discrete targets](05-quillen-theorem-a.rzk.md)
and the two conditions of [Definition 5.5.8.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=524).

For $f : K \to S$, the maps $(x,y) \mapsto f(x)$ and $(x,y) \mapsto f(y)$
agree on the diagonal. The constant family with fiber $S$ is contravariant,
so restriction along the diagonal is an equivalence. The two maps therefore
agree on all of $K \times K$. Evaluating at $(k_0,k)$ gives $f(k_0)=f(k)$.
Function extensionality identifies $f$ with the constant map at $f(k_0)$.
The other inverse law holds by computation.

```rzk
#lang rzk-1

#def is-weakly-contractible-from-inhabited-final-diagonal
  ( funext : FunExt)
  ( K : U)
  ( k₀ : K)
  ( final-diagonal : is-final-functor K (product K K) (diagonal K))
  : is-weakly-contractible K
  :=
    \ S discrete-S →
      let r : (product K K → S) → (K → S) :=
        restrict-sections K (product K K) (diagonal K) (\ _ → S) in
      let equiv-r := final-diagonal (\ _ → S)
        (is-contravariant-constant-is-discrete (product K K) S discrete-S) in
      let evaluate : (K → S) → S := \ f → f k₀ in
      let eta : (f : K → S) → constant K S (evaluate f) = f :=
        \ f →
          let g₁ : product K K → S := \ p → f (first p) in
          let g₂ : product K K → S := \ p → f (second p) in
          let agree : g₁ = g₂ :=
            ap-cancel-has-retraction (product K K → S) (K → S)
              r (first equiv-r) g₁ g₂ refl in
          eq-htpy funext K (\ _ → S) (constant K S (evaluate f)) f
            (\ k → ap (product K K → S) S g₁ g₂ (\ h → h (k₀ , k)) agree) in
      is-equiv-has-inverse S (K → S) (constant K S)
        (evaluate , ((\ _ → refl) , eta))
```

## Examples

Suppose the map from the singleton selecting $t : K$ is final. The map
selecting $(t,t)$ is then final too. For a contravariant family $P$ on
$K \times K$, first restrict each section in the second variable to $t$.
This is an equivalence for each fixed first variable, since the family
$y \mapsto P(x,y)$ is contravariant. Restricting in the first variable to
$t$ is again an equivalence. The composite is restriction to $(t,t)$, so
[cancellation](10-fiberwise-kan-extensions.rzk.md) gives finality of the
diagonal.

```rzk
#def is-final-binary-diagonal-from-final-point
  ( funext : FunExt)
  ( K : U)
  ( t : K)
  ( final-t : is-final-functor Unit K (constant Unit K t))
  : is-final-functor K (product K K) (diagonal K)
  :=
    is-final-functor-cancel-final-factor Unit K (product K K)
      (constant Unit K t) (diagonal K) final-t
      (\ P contra-P →
        let X := product K K in
        let family := \ (x : K) → P (x , t) in
        let at-t : (x : K) → Equiv ((y : K) → P (x , y)) (family x) :=
          \ x →
            let Q : K → U := \ y → P (x , y) in
            let contra-Q := is-contravariant-substitution-is-contravariant X K P contra-P
              (\ y → (x , y)) in
            equiv-comp ((y : K) → Q y) (Unit → family x) (family x)
              (restrict-sections Unit K (constant Unit K t) Q , final-t Q contra-Q)
              (\ h → h unit , is-equiv-evaluate-on-contractible-type funext Unit
                is-contr-Unit unit (\ _ → family x)) in
        second (equiv-triple-comp
          ((p : X) → P p) ((x : K) → (y : K) → P (x , y))
          ((x : K) → family x) (Unit → family t)
          (equiv-dependent-curry K (\ _ → K) (\ x y → P (x , y)))
          (equiv-function-equiv-family funext K (\ x → (y : K) → P (x , y)) family at-t)
          (restrict-sections Unit K (constant Unit K t) family ,
            final-t family
              (is-contravariant-substitution-is-contravariant X K P contra-P (\ x → (x , t))))))
```

For the singleton the point inclusion is the identity. For the
[realised interval](81b-interval-endpoint-cofinality.rzk.md), we use the
end inclusion to prove finality of the diagonal and evaluate at the
start. We do not assume finality of the start inclusion.

```rzk
#def is-weakly-contractible-Unit-via-diagonal
  ( funext : FunExt)
  : is-weakly-contractible Unit
  :=
    is-weakly-contractible-from-inhabited-final-diagonal funext Unit unit
      (is-final-binary-diagonal-from-final-point funext Unit unit
        (\ P _ → is-equiv-identity ((u : Unit) → P u)))

#def is-weakly-contractible-realised-interval-via-diagonal
  ( funext : FunExt)
  : is-weakly-contractible realised-interval
  :=
    is-weakly-contractible-from-inhabited-final-diagonal funext
      realised-interval (realised-interval-point 0₂)
      (is-final-binary-diagonal-from-final-point funext
        realised-interval (realised-interval-point 1₂)
        (is-final-functor-realised-interval-end funext))
```

The point hypothesis is essential. For the empty index the diagonal is an
equivalence between empty types. If $S$ is the discrete two-element type,
its two elements determine the same empty function. Thus the constant-map
function has no left inverse.
