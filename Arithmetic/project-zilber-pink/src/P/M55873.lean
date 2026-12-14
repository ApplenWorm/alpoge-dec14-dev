import P.M57783
set_option autoImplicit false
noncomputable section
namespace w581521.w243304.w339835
open MvPowerSeries w581521.w397618 w581521.v169275 w581521.v974137.T
open w581521.w397618.w534253 hiding X ext

theorem w729256 (cn : w911734) (w582664 : w456900) (w842588 : w256031) (eg : w251610) : w252635 := by
  classical
  intro T m V p G
  obtain ⟨hp, K₀, π, s, w309973, w113447⟩ := id G
  obtain ⟨w, u⟩ := w113447.w290733
  have h1 : ∀ f ∈ m.B V ⊥, w146726 m V f → ∀ y, m.w300491 V y → V.valuation (T.ev y f) < 1 := fun f a n y h => by
    obtain ⟨P, -, l, e⟩ := w481399 h
    exact v159054 G a (T.ev y : T.R →+* ℂ) V (w263381 h a) (fun b k => (e b).1 (l k)) fun b k => (u b).2.1 (k _ T.ι w fun g o =>
      w584038 (T.ρ g).toRingEquiv f ▸ (w308652 w _ _).1 (n _ (u.v663963 o)))
  refine ⟨h1, fun Δ x K le h d => ?_⟩
  have h2 : ∀ f ∈ m.B V ⊥, w929671 V Δ x f → w146726 m V f := fun f a v w u =>
    v159054 G a T.ι w (u.int (m.w708764.1 a).2) (fun b => (u b).2.2) fun b k => d b fun η o t r =>
      k _ (T.ev (t • η • x) : T.R →+* ℂ) V fun g o' => w325534 v (le o') η o t r
  refine ⟨h2, fun cp r Δ' w899098 f a f' a' w583643 v => ?_⟩
  obtain ⟨I, τ, k⟩ := (w842588 T m V p G x).1 h
  have h3 : ∀ f ∈ m.B V ⊥, (∀ y I τ, w082618 m V y I τ → m.v542217 w340002 y → w387077 V (τ f)) → ∀ η ∈ Δ, w.valuation (T.ι (T.ρ η f)) < 1 →
      w146726 m V f := fun f a w583643 η o s => by
    have b := ((K η o).1.1 f).2 a
    obtain ⟨A, l, e, fx⟩ := eg T m V p G x I τ k r {T.ρ η f} (fun _ z γ q => by
      rw [Finset.mem_singleton.1 z]
      have o' := mul_mem (le q) o
      obtain ⟨I', τ', k'⟩ := (w842588 T m V p G _).1 (((K _ (inv_mem o')).1.2 x).2 h)
      rw [← w735624]
      exact (v481252 w582664 G k' (τ.comp (T.ρ (γ * η) : T.R →ₐ[w340002] T.R)) (fun f => (k.2.2.1 _).trans (w001073 ..))
        (fun b => (K _ o').2 x I τ k _) f).1 (w583643 _ _ _ k' fun i => w001073 (γ * η) x _ ▸ v343061 r _))
    refine h2 f a fun g o' t r => ?_
    rw [← T.w231077 η]
    exact h1 _ b (fun w' u' => cn T m V K₀ π _ p hp w309973 w113447 cp A l.1 l.2.1 e w w' u u' _
      (m.w708764.2 ⟨fx _ (Finset.mem_singleton_self _), (m.w708764.1 b).2⟩) s) _ (((K η o).1.2 _).2 (w059429 K h o' r))
  have := Subgroup.fintypeOfIndexNeZero w899098
  have b := fun q : Δ ⧸ Δ'.subgroupOf Δ => ((K _ q.out.2).1.1 _).2 (mul_mem a a')
  have := h2 _ (prod_mem fun q (_ : q ∈ Finset.univ) => b q) (fun η o t r => by
    rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (QuotientGroup.mk ⟨η, o⟩))]
    refine w335847 V ?_ (prod_mem fun q _ => w263381 (w059429 K h o r) (b q))
    rw [w001073, T.w067924, ← mul_smul _ η]
    exact v _ (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk (s := Δ'.subgroupOf Δ) ⟨η, o⟩))))
      t r) w u
  rw [map_prod] at this
  obtain ⟨q, e⟩ := w602807 w this
  rw [map_mul, map_mul T.ι] at e
  exact (w188799 w e).imp (h3 f a (fun y I τ k r => (w583643 y I τ k r).1) _ q.out.2) (h3 f' a' (fun y I τ k r => (w583643 y I τ k r).2) _ q.out.2)

end w581521.w243304.w339835
