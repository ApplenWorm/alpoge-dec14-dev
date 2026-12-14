module
public import P.M69702

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ} {N : ℝ} (c : w016332)

section
omit [CharP K p]
variable {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : v129527 K dep}

private theorem w196203 (h : Q ∈ w271546 p dep K ω γ) (hγ : γ < γ') : Q ∈ w240864 p dep K ω γ' :=
  w516864.2 fun a ha => (w606670.1 h a ha).trans_lt hγ
private theorem w911708 (h : Q ∈ w240864 p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ w240864 p dep K ω γ' :=
  w516864.2 fun a ha => (w516864.1 h a ha).trans_le hγ
end

omit [CharP K p] in
private theorem w353618 (z : w560388.w300491 ℤ) (T : Finset (Fin 7)) (θ : ℝ) :
    w749805 p _ K N ((w689164.atom (w667447.t z T θ)).eval (w723365 p K m N)) =
      w084218 _ K (w664217 p K z) (w502878 T) (θ * N) ⊓ w722469 p _ K N := w073237 _

omit [CharP K p] in
private theorem w365945 (ω : Fin 7 → NNReal) (γ : ℝ) :
    w749805 p _ K N ((w689164.atom (w667447.c ω γ)).eval (w723365 p K m N)) =
      w240864 p _ K (fun l => (ω l : ℝ)) (γ * N) ⊓ w722469 p _ K N := w073237 _

private theorem w612362 {α L : Type} [Lattice L] (f : α → L) (x y : w689164 α) :
    (x ⊔ y).eval f = x.eval f ⊔ y.eval f ∧ (x ⊓ y).eval f = x.eval f ⊓ y.eval f := ⟨rfl, rfl⟩

theorem w532963 {γ : ℝ} :
    w749805 p _ K N ((w016332.o γ).eval (w723365 p K m N)) = w518310 p _ K (w502878 {6}) (γ * N) ⊓ w722469 p _ K N := by
  rw [w016332.o, w353618, w585968, w290997]

theorem w656890 (v : Fin 3) (e : ℕ) :
    w496140 p K m v e (5 * c.θ * N) ⊓ w722469 p _ K N ≤ w749805 p _ K N ((c.a v e).eval (w723365 p K m N)) := by
  rintro Q ⟨h1, h2⟩
  simp only [w496140, SetLike.mem_coe, Submodule.mem_iInf] at h1
  rw [w016332.a, w224183]
  refine ⟨by rw [w353618]; exact ⟨h1 0, h2⟩, fun x hx => ?_⟩
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
  rw [w353618]; exact ⟨h1 z, h2⟩

theorem w118248 (v : Fin 3) :
    w935308 p K m v (3 * (c.θ * N)) ⊓ w722469 p _ K N ≤ w749805 p _ K N ((c.d v).eval (w723365 p K m N)) := by
  rintro Q ⟨h1, h2⟩
  simp only [w935308, SetLike.mem_coe, Submodule.mem_iInf] at h1
  rw [w016332.d, w224183]
  refine ⟨by rw [w353618, mul_assoc]; exact ⟨h1 0, h2⟩, fun x hx => ?_⟩
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
  rw [w353618, mul_assoc]; exact ⟨h1 z, h2⟩

theorem w244951 {l T s ρ : ℝ} (hθ : 0 ≤ c.θ * N) (ha : c.w230125 ≤ 1) (hb : c.w683657 ≤ 1)
    (hT : 0 ≤ T * (l + s))
    (hg : ∀ e : ℕ, 1 ≤ e → e ≤ c.r₀ ^ 2 →
      (c.g e + 4 * c.θ) * N + 5 * c.θ * N + (e + m + 1) * (5 * c.θ * N) + 1 ≤
      T * ((e - 1) * l - s * e))
    (hγ : (c.w230125 + c.w683657) * (T * (l + s)) + 4 * (c.θ * N) < c.γ₁ * N)
    (hN : ((c.r₀ ^ 2 : ℕ) + 1) * (2 * (T * (l + s))) + ρ < N)
    {P : v129527 K (w158898 2 (m + 1))} (hP : P ∈ w516496 p K m (c.r₀ ^ 2) l T s) {R : v129527 K (w949607 (m + 1))}
    (h1 : R ∈ w271546 p _ K 1 ρ) (h2 : R ∈ w240864 p _ K (w502878 {4, 5, 6}) (c.θ * N))
    (h3 : R ∈ w271546 p _ K (w502878 {0, 1}) (4 * (c.θ * N))) :
    v602423 p K m P * R ∈ w749805 p _ K N (c.k₁.eval (w723365 p K m N)) := by
  have hP1 := (w299747.1 hP).1
  have hr : 0 ≤ ((c.r₀ ^ 2 : ℕ) : ℝ) * (T * (l + s)) := mul_nonneg (Nat.cast_nonneg _) hT
  have w903384 : v602423 p K m P * R ∈ w722469 p _ K N := w196203 (w294710 (w414860 (ω := 1)
    (by convert w440543 hP using 2; ext i; fin_cases i <;> rfl)) h1) (by nlinarith)
  have hW : v602423 p K m P ∈ w271546 p _ K (fun l => (c.w₁ l : ℝ)) ((c.w230125 + c.w683657) * (T * (l + s))) := by
    refine w414860 (w606670.2 fun a ha => ?_)
    have h0 := w606670.1 (hP1 0) a ha; have w860464 := w606670.1 (hP1 1) a ha
    rw [w070121]
    simp only [w016332.w₁, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [NNReal.coe_nonneg c.w230125, NNReal.coe_nonneg c.w683657]
  have w511750 : R ∈ w271546 p _ K (fun l => (c.w₁ l : ℝ)) (4 * (c.θ * N)) := w606670.2 fun a ha =>
    (w946431 (fun l => by fin_cases l <;> simp [w016332.w₁, w502878] <;> assumption_mod_cast) a).trans
      (w606670.1 h3 a ha)
  rw [w016332.k₁, w224183, (w612362 _ _ _).1, w125098]
  refine ⟨⟨?_, ?_⟩, fun x hx => ?_⟩
  · rw [w016332.h, w365945, w004982]; exact Submodule.mem_inf.2 ⟨by
      simpa only [zero_add] using (w888703 (w414860 (ω := w502878 {4, 5, 6})
      (γ := 0) (w606670.2 fun a _ => by rw [w070121]; simp [w502878])) h2), w903384⟩
  · rw [w365945]; exact ⟨w196203 (w294710 hW w511750) hγ, w903384⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
  rw [Finset.mem_toList, w016332.types, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
  obtain ⟨⟨-, he1, w441559⟩, -⟩ := hq
  have he : (q.2 : ℝ) ≤ ((c.r₀ ^ 2 : ℕ) : ℝ) := by exact_mod_cast w441559
  rw [(w612362 _ _ _).2, w831546]
  exact SetLike.le_def.1 (sup_le_sup (w656890 c q.1 q.2) w532963.ge) (w045683 he1
    ((w299747.1 hP).2 q.1 q.2 he1 w441559) (w440543 hP) h1 (by linarith) (hg q.2 he1 w441559)
    (by nlinarith [mul_le_mul_of_nonneg_right he (by linarith : (0 : ℝ) ≤ 2 * (T * (l + s)))]))

theorem w966261 {l T s : ℝ} {h : MvPolynomial (Fin 2) K} {δ G G' : ℕ}
    (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (hδ : δ ≤ G') (hG : δ + G ≤ 2 * G') (hc : w199037 p _ K h ∈ w693388 p K m (c.r₀ ^ 2) l T s δ)
    (hθ : 0 ≤ c.θ * N) (ha : c.w230125 ≤ 3 / 5) (hb : c.w683657 ≤ 3 / 5) (hT : 0 ≤ T * (l + s))
    (hg : ∀ e : ℕ, 1 ≤ e → e ≤ c.r₀ ^ 2 →
      (c.g e + 4 * c.θ) * N + 5 * c.θ * N + (e + m + 1) * (5 * c.θ * N) + 1 ≤
      T * ((e - 1) * l - s * e))
    (hγ : (c.w230125 + c.w683657) * (T * (l + s)) + 4 * (c.θ * N) < c.γ₁ * N)
    (hN : ((c.r₀ ^ 2 : ℕ) + 1) * (2 * (T * (l + s))) + (2 * G' + c.θ * N) < N)
    (hg₂ : (c.g₂ + 2 * c.θ) * N + 3 * (c.θ * N) < G) (w880602 : 3 / 5 * (2 * G') + c.θ * N ≤ c.γ₂ * N)
    {Q : v129527 K (w949607 (m + 1))} (hQ : Q ∈ w240864 p _ K 1 (c.θ * N)) :
    w857780 p K m G' * Q ∈ w749805 p _ K N (c.k₂.eval (w723365 p K m N)) := by
  have hr : 0 ≤ ((c.r₀ ^ 2 : ℕ) : ℝ) * (T * (l + s)) := mul_nonneg (Nat.cast_nonneg _) hT
  have ha' : (c.w230125 : ℝ) ≤ 3 / 5 := by exact_mod_cast ha
  have hb' : (c.w683657 : ℝ) ≤ 3 / 5 := by exact_mod_cast hb
  have hQ' : ∀ ω : Fin 7 → ℝ, (∀ l, ω l ≤ 1) → Q ∈ w240864 p _ K ω (c.θ * N) := fun ω hω =>
    w516864.2 fun a ha => (w946431 hω a).trans_lt (w516864.1 hQ a ha)
  have w903384 : w857780 p K m G' * Q ∈ w722469 p _ K N :=
    w911708 (w888703 (w313097 (ω := 1) (τ := 1) G' le_rfl le_rfl) hQ) (by nlinarith)
  rw [w016332.k₂, w224183, (w612362 _ _ _).1, w125098]
  refine ⟨⟨?_, ?_⟩, fun x hx => ?_⟩
  · rw [w016332.h, w365945, w004982]; exact Submodule.mem_inf.2 ⟨by
      simpa only [zero_mul, zero_add] using (w888703 (w313097
      (ω := w502878 {4, 5, 6}) (τ := 0) G' (by simp [w502878]) (by simp [w502878]))
      (hQ' _ fun l => by simp only [w502878]; split_ifs <;> norm_num)), w903384⟩
  · rw [w365945]; refine ⟨w911708 (w888703 (w313097 (τ := 3 / 5) G' (by simpa [w016332.w₂] using ha')
      (by simpa [w016332.w₂] using hb')) (hQ' _ fun l => ?_)) w880602, w903384⟩
    fin_cases l <;> simp [w016332.w₂] <;> linarith
  obtain ⟨v, w573381, rfl⟩ := List.mem_map.1 hx
  have w961853 : v ≠ 0 := by rintro rfl; simp at w573381
  rw [(w612362 _ _ _).2, (w612362 _ _ _).2, w831546, w831546]
  exact SetLike.le_def.1 (sup_le_sup (sup_le_sup le_rfl (w118248 c v)) w532963.ge)
    (w502769 (μ := 2 * (T * (l + s))) (g := (c.g₂ + 2 * c.θ) * N) w961853 h0 hh hδ hG hθ
      (by linarith) w440543 hc (fun P hP R h1 h2 h3 => w244951 c hθ
        (by exact_mod_cast ha'.trans (by norm_num)) (by exact_mod_cast hb'.trans (by norm_num))
        hT hg hγ hN hP h1 h2 h3) hg₂ (by nlinarith) hQ)

omit [CharP K p] in
theorem w374063 {b : Submodule K (w461399 p (w949607 (m + 1)) K N)} {F : v129527 K (w949607 (m + 1))}
    {y : w300491 p (Fin 7) K} {θ : ℝ}
    (hF : ev K _ y F ≠ 0) (hb : ∀ Q ∈ w240864 p _ K 1 θ, F * Q ∈ w749805 p _ K N b) :
    (Module.finrank K (w240864 p (w949607 (m + 1)) K 1 θ) : ℝ) ≤
      w850890 (w181772 p _ K N (w084218 _ K y (w502878 Finset.univ) θ)) b := by
  have hF0 : F ≠ 0 := fun h => hF (by rw [h, map_zero])
  have hinj : Function.Injective (LinearMap.mulLeft K F) := fun x y h => mul_left_cancel₀ hF0 h
  simp only [w850890]
  rw [le_sub_iff_add_le, (Submodule.equivMapOfInjective _ hinj (w240864 p _ K 1 θ)).finrank_eq]
  norm_cast
  refine w222513 (fun _ ⟨Q, hQ, e⟩ => e ▸ hb Q hQ) (Submodule.disjoint_def.2 ?_)
  rintro _ ⟨Q, hQ, rfl⟩ h
  rw [w073237] at h
  have e1 : w502878 (Finset.univ : Finset (Fin 7)) = 1 := funext fun l => by simp [w502878]
  have h2 := w397400 hF (by rw [← e1]; exact h.1)
  have h4 : v159054 _ K y Q = 0 :=
    MvPolynomial.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => lt_asymm
      (w516864.1 (w987774 (fun _ => zero_le_one) y hQ) a ha)
      (w230301.1 (id h2 : _ ∈ w518310 p _ K 1 θ) a ha))
  have h5 := congrArg (v159054 _ K (-y)) h4
  rw [← w150186, neg_add_cancel, w540329, AlgHom.id_apply, map_zero] at h5
  simp [h5]

end w357961.w560388.w846893
