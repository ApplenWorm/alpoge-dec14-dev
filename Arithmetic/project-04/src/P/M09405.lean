import P.M88647
import P.M38057
import P.M32187
import P.M29882
set_option autoImplicit false

namespace w258468.w819519.C
open IntermediateField GT w955610 w740347.w196953.J Submodule Set Filter w803620 w803620.w382974
open w803620.w230280 (w510753)
open w848704 (w687479)

theorem w285444 (lim : w803620.w719631) (rel : w803620.w243048) (w499190 : w803620.w681056) (w676138 : w803620.w846000) {k K σ : Type} [Field k] [CharZero k] [Field K]
    [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} (f : w387038 z D) [Algebra w687479 k]
    (w331580 : v021549 w687479 k) {μ : ValuationSubring K → ℕ} {m : ℕ} {g : K} (w586492 : g ≠ 0)
    (w113447 : w141995 D μ m (fun O => (ht z O)⁻¹ ^ (Fintype.card σ + 1)) (g ^ (Fintype.card σ + 1))) :
    span (adjoin k (range z)) {x | w141995 D μ (m + 1) (fun _ => 1) x} = ⊤ := by
  have w413455 := f.fg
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
  obtain ⟨M, w524152, w285131, -, lm⟩ := lim W red K _ (algebraMap _ K ∘ Z) (l + 1) 1 (span w687479 (range fun q : (τ ⊕ σ → Fin (l + 2)) × Option (Fin n) =>
    (g ^ (Fintype.card σ + 1)) ^ (l + 1) * (∏ i, algebraMap _ K (Z i) ^ (q.1 i).1) * q.2.elim 1 fun i => d * b i)) _ l.succ_pos (fg_span (finite_range _))
      (fg_span_singleton (g ^ (Fintype.card σ + 1))) D₁ f₁
  refine top_le_iff.1 ((w018907 red f₀ f₁ (w479638 b d0) (pow_ne_zero _ w586492) l.succ_pos w524152 w285131 (mem_span_singleton_self _)
    fun α a o => subset_span ⟨(fun i => ⟨α i, Nat.lt_succ_of_le (a i)⟩, o), rfl⟩).ge.trans (span_mono fun x w382937 => fun O o π u => ?_))
  have o' : w927134 w687479 O := o.v105279
  have h1 := w017923 z O
  have p0 : ∀ e : ℕ, 0 < O.valuation π ^ e := fun e => pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 u.1)) e
  have le : m - m ⌈/⌉ μ O ≤ m + 1 - (m + 1) ⌈/⌉ μ O := by
    have := w803620.w301416.w419307 m 1 (μ O)
    have := w803620.w301416.w799273 1 (μ O)
    omega
  generalize m + 1 - (m + 1) ⌈/⌉ μ O = e at le ⊢
  have w := ((r O o _ _ _).2 (w113447 O o π u)).smul (g' := (π ^ (m - m ⌈/⌉ μ O))⁻¹)
    (γ' := O.valuation (π ^ e)⁻¹ * (ht z O)⁻¹ ^ (Fintype.card σ + 1)) (mul_le_mul' (by
      rw [map_inv₀, map_inv₀, map_pow, map_pow]
      exact inv_anti₀ (p0 e) (pow_le_pow_of_le_one zero_le u.2.1.le le)) le_rfl)
  rw [mul_comm (_ : K)⁻¹, mul_inv_cancel_right₀ (pow_ne_zero _ u.1)] at w
  have w564077 : (π ^ e)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ u.1)
  have hG := (span_le (p := w404386 D₁ ((l + 1) * m) (O.valuation (π ^ e)⁻¹ ^ (l + 1) * (ht z O)⁻¹) w687479 o'.2)).2 (range_subset_iff.2 fun q : (τ ⊕ σ → Fin (l + 2)) × Option (Fin n) =>
    show w588642 D₁ O _ ((g ^ (Fintype.card σ + 1)) ^ (l + 1) * (∏ i, algebraMap _ K (Z i) ^ (q.1 i).1) * q.2.elim 1 fun i => d * b i) _ by
      rw [mul_assoc, mul_comm (_ ^ (l + 1))]
      refine (w.pow (l + 1)).smul ?_
      rw [mul_pow, mul_left_comm]
      generalize O.valuation (π ^ e)⁻¹ = B
      simp only [map_mul, map_prod, map_pow]
      refine mul_le_mul' le_rfl (w923779 h1 (Z := fun i => O.valuation (algebraMap _ K (Z i))) (fun i => (congrArg _ (w617143 i)).trans_le ((O.valuation_le_one_iff _).2 (o.2 _)))
        (fun i => (congrArg _ (congrFun w020316 i)).trans_le (w647261 z O i)) ?_ fun i => Nat.le_of_lt_succ (q.1 i).2)
      rcases q.2 with _ | i
      · exact (map_one _).trans_le (one_le_pow₀ h1)
      · exact ((map_mul _ _ _).trans_le (mul_le_mul' le_rfl (w647261 b O i))).trans (hl O o.2))
  rw [mul_comm x]
  refine (r O o _ _ _).1 ((lm O o' m _ w564077 ?_ x w382937).smul (by rw [← map_mul, mul_inv_cancel₀ (pow_ne_zero _ u.1), map_one]))
  rw [pow_one, one_mul]
  rcases h1.lt_or_eq with h | h
  · exact .inl ⟨_, mul_lt_of_lt_one_right (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 w564077)) _) (inv_lt_one_of_one_lt₀ h), fun y q => hG q⟩
  refine .inr ⟨fun y q => w588642.mono (hG q) (mul_le_of_le_one_right' (inv_le_one_of_one_le₀ h1)), fun y q =>
    (span_le (p := w404386 D₁ _ _ w687479 o'.2)).2 (singleton_subset_iff.2 ?_) q⟩
  have u' : w588642 D O 1 1 1 := ⟨z, fun i => (O.valuation_le_one_iff _).1 ((w647261 z O i).trans h.ge), by
    rw [show w707046 D z = 1 from (congrArg Matrix.det (Matrix.ext fun a c => (f.dual a c).trans Matrix.one_apply.symm)).trans Matrix.det_one]
    simp⟩
  have v := w.mul ((r O o _ _ _).2 u')
  rw [mul_one, mul_one, ← h, inv_one, one_pow, mul_one] at v
  exact v

theorem w323042 (lim : w803620.w719631) (rel : w803620.w243048) (w499190 : w803620.w681056) (w676138 : w803620.w846000) (w988774 : w258468.C.w605964) (w706332 : w803620.w015025) : w258468.C.w026154 := by
  rintro k K _ _ _ _ w413455 σ _ _ z D f _ μ l w331580 _ ⟨w702372, y, g, ty, n, hg⟩ m hm
  obtain ⟨r, -, ch⟩ := w988774 k K w413455 σ z D f
  obtain ⟨D', f', -⟩ := (w676138 k K w413455 σ y ty).1
  obtain ⟨c, c0, hc⟩ := ch k σ y D' f'
  have eq : ∀ a w x, w141995 D' μ a w (x * c ^ a) ↔ w141995 D μ a w x := fun a w x =>
    forall₂_congr fun O o => forall₂_congr fun π _ => by rw [mul_right_comm, hc O o]
  have sp := w285444 lim rel w499190 w676138 f' w331580 (mul_ne_zero n (pow_ne_zero l c0))
    (w425095 w706332 f' ((eq _ _ _).2 (low fun a q => ((r μ l).1 _).1 (hg a q))) _)
  rw [mul_comm l] at sp
  refine w803620.w648632.w865349 (w258468.C.w608293 D μ) (((r μ 0).1 _).2 C.w586492) (w353355 w988774 w706332 f μ) y (c := Fintype.card σ + 1) w702372 n
    (mul_one g ▸ hg 1 (.inl rfl)) (fun i => mul_comm g _ ▸ hg _ (.inr ⟨i, rfl⟩)) (top_le_iff.1 fun x _ => ?_)
    (le_trans (by nlinarith [Nat.zero_le (Fintype.card σ * l), Nat.zero_le (l * l)]) hm)
  have q := pow_ne_zero ((Fintype.card σ + 1) * l + 1) c0
  rw [← mul_inv_cancel_right₀ q x]
  have le : span (adjoin k (range y)) {x | w141995 D' μ ((Fintype.card σ + 1) * l + 1) (fun _ => 1) x} ≤
      (span (adjoin k (range y)) (w258468.C.w608293 D μ ((Fintype.card σ + 1) * l + 1) : Set K)).comap
        (LinearMap.mulRight (adjoin k (range y)) (c ^ ((Fintype.card σ + 1) * l + 1))⁻¹) := span_le.2 fun a s =>
    Submodule.mem_comap.2 (subset_span (((r μ _).1 (a * _)).2 ((eq _ _ _).1 ((inv_mul_cancel_right₀ q a).symm ▸ s))))
  exact Submodule.mem_comap.1 (le (sp.ge (Submodule.mem_top (x := x * c ^ ((Fintype.card σ + 1) * l + 1)))))

end w258468.w819519.C
