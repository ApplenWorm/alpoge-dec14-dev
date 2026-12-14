import P.M55354
import P.M38057
set_option autoImplicit false

namespace w258468.w001413
open IntermediateField GT w955610 w740347.w196953.J Submodule Set Filter w803620 w803620.w382974
open w740347.w196953 (w727035 w398963 w199037)
open w740347.w821864 (w682062 w696482 v035323 w537204 w595857)
open w740347.w821864.w961996 (w155066 w499298)
open w803620.w230280 (w510753 v099498 nz w841755)
open w848704 (w687479)

theorem w440172 {Γ σ τ : Type} [LinearOrderedCommGroupWithZero Γ] [Fintype σ] [Fintype τ] {h ν : Γ} (h1 : 1 ≤ h) {Z : τ ⊕ σ → Γ} (a : ∀ i, Z (.inl i) ≤ 1) (b : ∀ i, Z (.inr i) ≤ h)
    {l s : ℕ} (n : ν ≤ h ^ l) {α : τ ⊕ σ → ℕ} (c : ∀ i, α i ≤ s) : (∏ i, Z i ^ α i) * ν * 1 ≤ h ^ (s * Fintype.card σ + l) := by
  have p : ∏ i, Z i ^ α i ≤ 1 * (h ^ s) ^ Fintype.card σ := by
    rw [Fintype.prod_sum_type]
    exact mul_le_mul' (Finset.prod_le_one' fun i _ => pow_le_one' (a i) _)
      (Finset.prod_le_pow_card _ _ _ fun i _ => (pow_le_pow_left' (b i) _).trans (pow_le_pow_right' h1 (c _)))
  refine (mul_le_mul' (mul_le_mul' p n) le_rfl).trans_eq ?_
  rw [one_mul, mul_one, ← pow_mul, ← pow_add]

theorem w164772 {W : w696482 w687479} (red : v035323 W) {E K σ ι : Type} [Field E] [Field K] [Algebra w687479 E] [Algebra w687479 K] [w682062 w687479 E] [w682062 w687479 K] [Algebra E K]
    [IsScalarTower w687479 E K] [Fintype σ] [DecidableEq σ] [Finite ι] {z : σ → E} {D₀ : σ → Derivation w687479 E E} {D : σ → Derivation w687479 K K} (f₀ : w387038 z D₀)
    (f : w387038 (algebraMap E K ∘ z) D) {μ : ι → K} (top : span E (range μ) = ⊤) {ω : K} (w322938 : ω ≠ 0) {s e : ℕ} (s0 : 0 < s) {G H M : Submodule w687479 K} (w524152 : M.FG)
    (w113447 : w740347.w821864.w767388 W (algebraMap E K ∘ z) s G {1} (fun _ => H) M) (hH : 1 ∈ H)
    (hG : ∀ α : σ → ℕ, (∀ i, α i ≤ s) → ∀ o : Option ι, ω ^ e * (∏ i, algebraMap E K (z i) ^ α i) * o.elim 1 μ ∈ G) : span E (M : Set K) = ⊤ := by
  have : w682062 w687479 w687479 := w510753 (fg_top_iff.2 inferInstance)
  obtain ⟨w456038, -, w475049, w303567⟩ := w537204 W red E K
  have e0 : ∃ᶠ p in w727035, p.Prime ∧ p ≡ 1 [MOD s] := frequently_inf_principal.2 ((Nat.frequently_atTop_modEq_one s0.ne').mono fun _ a => ⟨a.1, a⟩)
  obtain ⟨p, ⟨pp, p1⟩, ⟨⟨o⟩, -⟩, ⟨⟨o₁⟩, _, _⟩, ⟨⟨o₂⟩, -⟩, w087246, w105579, w358612, w862949, w343697, m1, n1, w066881, w894543⟩ := (e0.and_eventually (w456038.and ((w537204 W red w687479 K).1.and ((w537204 W red w687479 E).1.and
    ((w475049 _ (finite_range μ)).and ((w303567 _ _ (fg_span (finite_range μ)) (w796661 w524152)).1.and (((w595857 W red E E).2 σ z D₀ (v099498 f₀)).and (((w595857 W red K K).2 σ _ D (v099498 f)).and
      (Eventually.and w113447 ((red.mem K ω).and ((nz red w322938).and ((eventually_all.2 fun i => red.mem K (algebraMap E K (z i))).and
        (eventually_all.2 fun i => red.mem K (μ i)))))))))))))).exists
  obtain ⟨j, hj⟩ : ∃ j, p = s * (j + 1) + 1 := by
    obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' pp.one_le).1 p1.symm
    have := pp.two_le
    rcases j with _ | j
    · omega
    · exact ⟨j, by omega⟩
  obtain ⟨w157028, w636983, -⟩ := w358612
  obtain ⟨D', fr', -⟩ := w862949
  obtain ⟨C₀, c₀⟩ := w740347.w196953.w023119 _ _ _ σ _ w157028 pp w636983
  obtain ⟨C, c⟩ := w740347.w196953.w023119 _ _ _ σ _ D' pp fr'
  refine top_le_iff.1 (top.ge.trans (w105579.2.2 (le_top.trans (w395834 (w398963 (W E p) ∘ z) (w398963 (W K p) ∘ μ) C c₀.gen c.lin
    ⟨_, (c.mon fun _ => ⟨p - 1, Nat.sub_lt pp.pos one_pos⟩).trans (if_pos fun _ => Nat.sub_add_cancel pp.one_le)⟩ ?_
      (c := (w398963 (W K p) ω ^ e) ^ (j + 1) * w398963 (W K p) 1) (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ n1)) ((w499298 (W := W K p)).trans_ne one_ne_zero)) _ fun α i => ?_))))
  · rw [range_comp, ← w087246.1, top]
    intro x _
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective (R := W K p) x
    exact subset_span ⟨a, trivial, w155066 a⟩
  have hb : ∀ α : σ → ℕ, (∀ i, α i ≤ s) → ∀ u : Option ι, u.elim 1 μ ∈ W K p →
      w398963 (W K p) ω ^ e * (∏ i, w398963 (W K p) (algebraMap E K (z i)) ^ α i) * w398963 (W K p) (u.elim 1 μ) ∈ w199037 (W w687479 p) (W K p) G := fun α l u q => by
    rw [← w960845 m1 q w066881]
    exact w841755 (hG α l u)
  have x := w343697 C c (j + 1) 1 (Finset.mem_singleton_self _) hj _ (Submodule.mul_mem_mul (w883369 (w199037 (W w687479 p) (W K p) G) (w398963 (W K p) ω ^ e) (w398963 (W K p) (μ i))
    (fun i => w398963 (W K p) (algebraMap E K (z i))) s (fun α l => by rw [← w499298 (W := W K p)]; exact hb α l none (one_mem _)) (fun α l => hb α l (some i) (w894543 i)) j (fun i => α i)
    fun i => Nat.le_of_lt_succ ((α i).2.trans_eq hj)) (w841755 (W := W w687479 p) (W' := W K p) hH))
  refine subset_span (image_mono subset_span (mem_of_eq_of_mem (congrArg C ?_) x))
  rw [Finset.prod_congr rfl fun j _ => congrArg (· ^ (α j).1)
    (show algebraMap (w740347.w196953.w452652 (W E p)) (w740347.w196953.w452652 (W K p)) ((w398963 (W E p) ∘ z) j) = w398963 (W K p) (algebraMap E K (z j)) from o.w221899.2 _), Function.comp_apply]
  ring

theorem w511860 (lim : w803620.w719631) (rel : w803620.w243048) (w499190 : w803620.w681056) (w676138 : w803620.w846000) : w258468.w190694 := by
  intro k K _ _ _ _ w413455 σ _ _ z D f _ w331580 c c0 ne m m0
  obtain ⟨g, w113447, w586492⟩ := (Submodule.ne_bot_iff _).1 ne
  replace w113447 := w106561.1 w113447
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0.ne'
  classical
  let _ : Algebra w687479 K := ((algebraMap k K).comp (algebraMap w687479 k)).toAlgebra
  have : IsScalarTower w687479 k K := .of_algebraMap_eq fun _ => rfl
  obtain ⟨τ, _, t, w320200⟩ := v042171 w331580
  obtain ⟨w864189, w208379⟩ := w803620.w382974.v121055 f.tb
  have := f.fin
  have : IsScalarTower w687479 (adjoin k (range z)) K := .of_algebraMap_eq fun _ => rfl
  have w767909 : v021549 w687479 (adjoin k (range z)) := v021549.trans w331580 w864189
  have fK' : v021549 w687479 K := v021549.trans w331580 w413455
  have := w510753 w767909
  have := w510753 fK'
  obtain ⟨Z, w527074, w617143, w020316⟩ : ∃ Z : τ ⊕ σ → adjoin k (range z), IsTranscendenceBasis w687479 Z ∧ (∀ i, algebraMap _ K (Z (.inl i)) = algebraMap k K (t i)) ∧
      (algebraMap _ K ∘ Z) ∘ Function.Embedding.inr = z := ⟨_, w398686 w320200 w208379, fun _ => rfl, rfl⟩
  obtain ⟨D₀, f₀, -⟩ := (w676138 w687479 _ w767909 _ Z w527074).1
  obtain ⟨D₁, f₁, -⟩ := (w676138 w687479 K fK' _ (algebraMap _ K ∘ Z) (by
    rw [show algebraMap _ K ∘ Z = Sum.elim (algebraMap k K ∘ t) z from funext (Sum.forall.2 ⟨w617143, congrFun w020316⟩)]
    exact w398686 w320200 f.tb)).1
  have r := (rel w687479 k K _ σ _ D₁ D Function.Embedding.inr f₁ (by rw [w020316]; exact f) (Sum.forall.2 ⟨fun i _ => ⟨_, (w617143 i).symm⟩, fun i n => (n ⟨i, rfl⟩).elim⟩)).2
  obtain ⟨n, ⟨b⟩⟩ : ∃ n, Nonempty (Module.Basis (Fin n) (adjoin k (range z)) K) := ⟨_, ⟨Module.finBasis _ _⟩⟩
  obtain ⟨d, d0, l, hl⟩ := w499190 k K σ _ z b fun i => f.tb.isAlgebraic_field.isAlgebraic _
  obtain ⟨W, red⟩ := w740347.w821864.v144078 (k := w687479)
  obtain ⟨s, hs⟩ : ∃ s, s = c * (l + 1) := ⟨_, rfl⟩
  have w222901 : l < s := hs ▸ Nat.le_mul_of_pos_left _ c0
  obtain ⟨M, w524152, w285131, -, lm⟩ := lim W red K _ (algebraMap _ K ∘ Z) s 1 (span w687479 (range fun q : (τ ⊕ σ → Fin (s + 1)) × Option (Fin n) =>
    g ^ (a * (l + 1)) * (∏ i, algebraMap _ K (Z i) ^ (q.1 i).1) * q.2.elim 1 fun i => d * b i)) _ (Nat.zero_lt_of_lt w222901) (fg_span (finite_range _))
      (fg_span_singleton 1) D₁ f₁
  have top := w164772 red f₀ f₁ (w479638 b d0) w586492 (Nat.zero_lt_of_lt w222901) w524152 w285131 (mem_span_singleton_self _)
    fun α a o => subset_span ⟨(fun i => ⟨α i, Nat.lt_succ_of_le (a i)⟩, o), rfl⟩
  obtain ⟨x, w382937, x0⟩ : ∃ x ∈ M, x ≠ 0 := by
    by_contra h
    exact bot_ne_top ((span_eq_bot.2 fun x w382937 => by_contra fun n => h ⟨x, w382937, n⟩).symm.trans top)
  refine ⟨x, x0, fun O o => ?_⟩
  have o' : w927134 w687479 O := o.v105279
  have h1 := w017923 z O
  have w : w588642 D₁ O (s * a) (g ^ (a * (l + 1))) 1 := by
    have := ((r O o _ _ _).2 (w113447 O o)).pow (a * (l + 1))
    rwa [one_pow, show a * (l + 1) * c = s * a by rw [hs]; ring] at this
  have hG := (span_le (p := w404386 D₁ (s * a) (ht z O ^ (s * Fintype.card σ + l)) w687479 o'.2)).2 (range_subset_iff.2 fun q : (τ ⊕ σ → Fin (s + 1)) × Option (Fin n) =>
    show w588642 D₁ O _ (g ^ (a * (l + 1)) * (∏ i, algebraMap _ K (Z i) ^ (q.1 i).1) * q.2.elim 1 fun i => d * b i) _ by
      rw [mul_assoc, mul_comm (_ ^ (a * (l + 1)))]
      refine w.smul ?_
      simp only [map_mul, map_prod, map_pow]
      refine w440172 h1 (Z := fun i => O.valuation (algebraMap _ K (Z i))) (fun i => (congrArg _ (w617143 i)).trans_le ((O.valuation_le_one_iff _).2 (o.2 _)))
        (fun i => (congrArg _ (congrFun w020316 i)).trans_le (w647261 z O i)) ?_ fun i => Nat.le_of_lt_succ (q.1 i).2
      rcases q.2 with _ | i
      · exact (map_one _).trans_le (one_le_pow₀ h1)
      · exact ((map_mul _ _ _).trans_le (mul_le_mul' le_rfl (w647261 b O i))).trans (hl O o.2))
  obtain ⟨β, -, w564077, hβ⟩ := w549013 z O
  refine (r O o _ _ _).1 ((lm O o' a (β ^ (Fintype.card σ + 1)) (pow_ne_zero _ w564077) ?_ x w382937).mono (by rw [map_pow, hβ]))
  rw [map_pow, hβ, ← pow_mul, pow_one, one_mul]
  have lt : s * Fintype.card σ + l < (Fintype.card σ + 1) * s := by rw [add_mul, mul_comm s, one_mul]; exact Nat.add_lt_add_left w222901 _
  rcases h1.lt_or_eq with h | h
  · exact .inl ⟨_, pow_lt_pow_right₀ h lt, fun y q => hG q⟩
  refine .inr ⟨fun y q => w588642.mono (hG q) (pow_le_pow_right' h1 lt.le), fun y q => w588642.mono ((span_le (p := w404386 D₁ _ 1 w687479 o'.2)).2 (singleton_subset_iff.2 ?_) q) (one_le_pow₀ h1)⟩
  have u : w588642 D O 1 1 1 := ⟨z, fun i => (O.valuation_le_one_iff _).1 ((w647261 z O i).trans h.ge), by
    rw [show w707046 D z = 1 from (congrArg Matrix.det (Matrix.ext fun a c => (f.dual a c).trans Matrix.one_apply.symm)).trans Matrix.det_one]
    simp⟩
  have v := ((r O o _ _ _).2 u).pow (a + 1)
  rw [mul_one, one_pow, one_pow] at v
  exact v
end w258468.w001413
