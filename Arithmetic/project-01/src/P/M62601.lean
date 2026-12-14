import P.M86316
import P.M19641
import P.M00954

namespace w595962

open w242173.K Height Module NumberField

variable {g M N c c' : ℕ} {K L κ : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  [Fintype κ] {δ ω : κ → L} {i : L →+* ℂ} {Ω : Matrix (Fin g) (Fin g) ℂ} (D : w554664 K L Ω M N) {a : V (Fin g)}
  {p y : w529675 (Fin g) N → L}

private theorem w577988 {α : Type} {q : ℕ} {F : α → V (Fin g) → ℂ} (h : ∀ s, w884518 M Ω q (F s))
    (t : Finset α) : w884518 M Ω (t.card * q) fun a => ∏ s ∈ t, F s a := by
  simpa only [Finset.sum_const, smul_eq_mul, Finset.prod_fn] using w884518.v227210 t (d := fun _ => q) fun s _ => h s

open Classical in
private noncomputable def v973109 {β : Type} (J : {s : L ≃ₐ[K] L // s ≠ 1} → β) (b : β) (s : L ≃ₐ[K] L) : β :=
  if h : s = 1 then b else J ⟨s, h⟩

omit [IsGalois K L] in
open Classical in
private theorem w766683 {β : Type} (F : (L ≃ₐ[K] L) → β → ℂ) (J : {s : L ≃ₐ[K] L // s ≠ 1} → β) (b : β) :
    ∏ s, F s (v973109 J b s) = F 1 b * ∏ s, F s.1 (J s) := by
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ 1, v973109, dite_eq_left rfl]
  exact congrArg _ (Finset.prod_congr rfl fun s _ => by rw [v973109, dite_eq_right s.2])

namespace w554664

theorem w884081 (u : L ≃ₐ[K] L) (J : (L ≃ₐ[K] L) → w529675 (Fin g) N) :
    w884518 M Ω (finrank K L * N ^ 2) fun a => ∏ s, D.form (u * s) (J s) a := by
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
  exact w577988 (fun s => D.isSection (u * s) (J s)) _

omit [Fintype κ] in
theorem w359723 (i : L →+* ℂ) (δ : κ → L) (v) : w884518 M Ω (finrank K L * N ^ 2) (D.trace i δ v) := by
  have h := Finset.sum_induction (s := Finset.univ)
    (fun (u : L ≃ₐ[K] L) a => i (u (δ v.1)) * ∏ s, D.form (u * s) (v.2 s) a) (w884518 M Ω (finrank K L * N ^ 2))
    (fun _ _ => .add) .v665726 fun u _ => zero_add (finrank K L * N ^ 2) ▸ (w884518.const _).mul (D.w884081 u v.2)
  rwa [Finset.sum_fn] at h

omit [Fintype κ] in
theorem w730684 (δ : κ → L) (hp : ∀ s : L ≃ₐ[K] L, v760179 i (s ∘ p) fun b => D.form s b a) :
    v760179 (i.comp (algebraMap K L)) (w902920 K δ p) (D.trace i δ · a) := by
  choose e e₀ he using hp
  refine ⟨∏ s, e s, Finset.prod_ne_zero_iff.2 fun s _ => e₀ s, funext fun v => ?_⟩
  rw [Pi.smul_apply, Function.comp_apply, RingHom.comp_apply, w902920, trace_eq_sum_automorphisms, map_sum, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [fun s b => congrFun (he s) b, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Finset.prod_mul_distrib,
    map_mul, map_prod, AlgEquiv.mul_apply]
  rw [← Equiv.prod_comp (Equiv.mulLeft u) e]
  exact mul_left_comm _ _ _

private noncomputable def w593418 (a : V (Fin g)) (u : L ≃ₐ[K] L) :
    Matrix ((L ≃ₐ[K] L) → w529675 (Fin g) N) (Option (Fin g)) ℂ :=
  w789767 (fun J x => ∏ s, D.form (u * s) (J s) x) a

omit [Fintype κ] in
private theorem w560349 (i : L →+* ℂ) (δ : κ → L) (a : V (Fin g)) : w789767 (D.trace i δ) a =
    Matrix.of fun v j => ∑ u : L ≃ₐ[K] L, i (u (δ v.1)) * D.w593418 a u v.2 j := by
  ext v j
  exact w290643 (φ := fun u (v : κ × ((L ≃ₐ[K] L) → w529675 (Fin g) N)) x => ∏ s, D.form (u * s) (v.2 s) x)
    (fun u v => (D.w884081 u v.2).w499379) (fun u v => i (u (δ v.1))) a v j

omit [IsGalois K L] in
open Classical in
private theorem w832723 (w976298 : w421579 Ω) (N₀ : N ≠ 0) (a : V (Fin g)) : ∃ e : ℂ, e ≠ 0 ∧ ∀ J I,
    w368697 (D.w593418 a 1) (fun t => v973109 J (I t)) =
      (∏ s, D.form s.1 (J s) a) ^ (g + 1) * (e * v466447 N Ω ((N : ℝ) • a) I) := by
  obtain ⟨e, e₀, he⟩ := w796392 w976298 N₀ a
  refine ⟨e, e₀, fun J I => ?_⟩
  have h := congrFun (w223958 (fun b => (D.isSection 1 b).w499379)
    (w577988 (fun s => D.isSection s.1 (J s)) Finset.univ).w499379 a) I
  rw [show D.form 1 = fun b x => v779970 N Ω ((N : ℝ) • x) b from funext₂ D.w800783, he] at h
  refine Eq.trans (congrArg Matrix.det ?_) h
  ext t j
  simp only [w593418, w789767, Matrix.submatrix_apply, Matrix.of_apply, one_mul, ← D.w800783,
    fun x => w766683 fun s b => D.form s b x]

theorem w331688 (w976298 : w421579 Ω) (h : w577365 c δ ω) (N₀ : N ≠ 0) (hN : Even N)
    (ne : ∀ s, ∃ b, D.form s b a ≠ 0) : w368697 (w789767 (D.trace i δ) a) ≠ 0 := by
  classical
  choose J w513829 using ne
  obtain ⟨e, e₀, he⟩ := D.w832723 w976298 N₀ a
  obtain ⟨I, hI⟩ := Function.ne_iff.1 (w117025 N₀ hN Ω w976298 ((N : ℝ) • a))
  rw [w560349]
  refine h.w263324 i (Function.ne_iff.2 ⟨fun t => v973109 (fun s => J s.1) (I t), ?_⟩)
  rw [he]
  exact mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun s _ => w513829 s)) (mul_ne_zero e₀ hI)

theorem w908750 (w976298 : w421579 Ω) (h : w577365 c δ ω) (N₀ : N ≠ 0) (hN : Even N) (w464261 : w545929 g N c')
    (hy : v760179 i y (w071700 N Ω)) (hp : ∀ s : L ≃ₐ[K] L, v760179 i (s ∘ p) fun b => D.form s b a) {π}
    (hπ : v760179 (i.comp (algebraMap K L)) π (w368697 (w789767 (D.trace i δ) a))) :
    logHeight y / finrank K L - finrank ℚ K * ((c' + (g + 1) * ((Fintype.card κ + finrank ℚ L) * c) : ℕ) +
      (g + 1) * Real.log |(discr K : ℝ)|) + (g + 1) * logHeight (w902920 K δ p) ≤ logHeight π := by
  classical
  rw [w560349] at hπ
  obtain ⟨Y, ⟨u, u₀, hu⟩, hY⟩ := h.w451181 i (D.w593418 a) hπ
  obtain ⟨e, e₀, he⟩ := D.w832723 w976298 N₀ a
  have hx : v760179 i p (v779970 N Ω ((N : ℝ) • a)) := by simpa only [D.w800783] using! hp 1
  choose f f₀ hf using hp
  have t₀ := w117025 N₀ hN Ω w976298 ((N : ℝ) • a)
  have p₀ : p ≠ 0 := by
    rintro rfl
    obtain ⟨r, -, hr⟩ := hx
    refine t₀ (funext fun I => Matrix.det_eq_zero_of_column_eq_zero none fun t => ?_)
    simpa [v779970] using congrFun hr (I t)
  obtain ⟨b, hb⟩ := Function.ne_iff.1 p₀
  let E (J : {s : L ≃ₐ[K] L // s ≠ 1} → w529675 (Fin g) N) : L :=
    ∏ s : {s : L ≃ₐ[K] L // s ≠ 1}, s.1 (p (J s))
  have E₀ : E (fun _ => b) ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => by simpa using hb
  have F₀ : ∏ s : {s : L ≃ₐ[K] L // s ≠ 1}, f s.1 ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => f₀ s
  have h₁ (J I) : u * i (Y fun t => v973109 J (I t)) =
      ((∏ s : {s : L ≃ₐ[K] L // s ≠ 1}, f s.1) * i (E J)) ^ (g + 1) * (e * v466447 N Ω ((N : ℝ) • a) I) := by
    refine (congrFun hu _).symm.trans ((he J I).trans ?_)
    simp only [fun s b => congrFun (hf s) b, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Finset.prod_mul_distrib,
      E, map_prod]
  let w (I : Option (Fin g) → w529675 (Fin g) N) : L := (Y fun t => v973109 (fun _ => b) (I t)) / E (fun _ => b) ^ (g + 1)
  have h₂ (I) : v466447 N Ω ((N : ℝ) • a) I =
      u / ((∏ s : {s : L ≃ₐ[K] L // s ≠ 1}, f s.1) ^ (g + 1) * e) * i (w I) := by
    have := (map_ne_zero i).2 E₀
    rw [map_div₀, map_pow, div_mul_div_comm, h₁, mul_pow]
    field_simp
  have w₀ : w ≠ 0 := fun z => t₀ (funext fun I => by simp [h₂, z])
  have h₃ (J I) : (Y fun t => v973109 J (I t)) = (E ^ (g + 1)) J * w I := by
    refine i.injective (mul_left_cancel₀ u₀ ?_)
    rw [h₁, h₂, map_mul, Pi.pow_apply, map_pow, mul_pow]
    field_simp
  have d₀ : (0 : ℝ) < finrank K L := Nat.cast_pos.2 finrank_pos
  have d₁ : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have h₄ : logHeight E + logHeight p = finrank K L * logHeight p := by
    have k (s : L ≃ₐ[K] L) : logHeight (fun b => s (p b)) = logHeight p :=
      (div_left_inj' d₁.ne').1 (w823596.w384056.w276655 (s : L →+* L) p)
    rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
      Fintype.sum_eq_add_sum_subtype_ne _ 1, add_comm,
      logHeight_fun_prod_eq (x := fun (s : {s : L ≃ₐ[K] L // s ≠ 1}) b => s.1 (p b))
        fun s => Function.ne_iff.2 ⟨b, by simpa using hb⟩]
    simp only [k]
  have h₅ := logHeight_comp_le (fun (q : (_ → w529675 (Fin g) N) × (_ → w529675 (Fin g) N)) t => v973109 q.1 (q.2 t)) Y
  simp only [Function.comp_def, h₃] at h₅
  rw [logHeight_fun_mul_eq (Function.ne_iff.2 ⟨fun _ => b, pow_ne_zero _ E₀⟩) w₀, logHeight_pow] at h₅
  have h₆ := w464261 L i Ω _ y p w w976298 hy hx ⟨_, div_ne_zero u₀ (mul_ne_zero (pow_ne_zero _ F₀) e₀), funext h₂⟩
  have h₇ := mul_le_mul_of_nonneg_left (h.w137477 (K := K) p)
    (show (0 : ℝ) ≤ finrank K L * (g + 1) by positivity)
  rw [sub_add_eq_add_sub, sub_le_iff_le_add, ← le_sub_iff_add_le, div_le_iff₀ d₀]
  rw [Fintype.card_option, Fintype.card_fin] at hY
  rw [← finrank_mul_finrank ℚ K L] at h₆ h₇ hY ⊢
  push_cast at h₅ h₆ h₇ hY ⊢
  linear_combination h₅ + h₆ + h₇ + hY - (g + 1) * h₄

end w554664

end w595962
