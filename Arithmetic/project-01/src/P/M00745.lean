import Mathlib
set_option autoImplicit false

namespace w740347.w196953.w293400
open Function Finset

theorem w248965 {ι A B : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid A] [AddCommGroup B] (F : (ι → A) → B)
    (w081924 : ∀ w i x y, F (update w i (x + y)) = F (update w i x) + F (update w i y)) (G : Set A)
    (hG : ∀ w, (∀ b, w b ∈ G) → F w = 0) (w : ι → A) (hw : ∀ b, w b ∈ AddSubmonoid.closure G) : F w = 0 := by
  have key : ∀ s : Finset ι, ∀ w : ι → A, (∀ b, w b ∈ AddSubmonoid.closure G) → (∀ b, b ∉ s → w b ∈ G) → F w = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun w _ h => hG w fun b => h b (by simp)
    | insert i s _ ih =>
      intro w h1 h2
      have : ∀ x ∈ AddSubmonoid.closure G, F (update w i x) = 0 := by
        intro x hx
        induction hx using AddSubmonoid.closure_induction with
        | mem x hx =>
          refine ih _ (fun b => ?_) (fun b hb => ?_)
          · by_cases e : b = i
            · subst e; simpa using AddSubmonoid.subset_closure hx
            · simpa [e] using h1 b
          · by_cases e : b = i
            · subst e; simpa using hx
            · simpa [e] using h2 b (by simp [e, hb])
        | zero => have := w081924 w i 0 0; simpa using this
        | add x y _ _ hx hy => rw [w081924, hx, hy, add_zero]
      simpa using this _ (h1 i)
  exact key univ w hw (by simp)

variable {k L σ : Type} [Field k] [Field L] [Algebra k L] [Fintype σ] [DecidableEq σ] {p : ℕ} [hp : Fact p.Prime]

section
variable {z : σ → L} {C : L →+ L} (lin : ∀ a b, C (a ^ p * b) = a * C b)
  (mon : ∀ α : σ → Fin p, C (∏ i, z i ^ (α i).1) = if ∀ i, (α i).1 + 1 = p then 1 else 0)
omit [DecidableEq σ]
include lin mon in
theorem w021115 (γ : σ → ℕ) (j : σ) (hj : γ j % p + 1 ≠ p) : C (∏ i, z i ^ γ i) = 0 := by
  have e : ∏ i, z i ^ γ i = (∏ i, z i ^ (γ i / p)) ^ p * ∏ i, z i ^ (γ i % p) := by
    rw [← prod_pow, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← pow_mul, ← pow_add, Nat.div_add_mod']
  have h : C (∏ i, z i ^ (γ i % p)) = _ := mon fun i => ⟨γ i % p, Nat.mod_lt _ hp.out.pos⟩
  rw [ite_eq_right fun h => hj (h j)] at h
  rw [e, lin, h, mul_zero]

include mon in
theorem w905648 : C (∏ i, z i ^ (p - 1)) = 1 := by
  have h0 := hp.out.pos
  have h : C (∏ i, z i ^ (p - 1)) = _ := mon fun _ => ⟨p - 1, by omega⟩
  rwa [ite_eq_left fun _ => show p - 1 + 1 = p by omega] at h
end

variable [CharP L p]

theorem w839729 {z h : σ → L} {C : L →+ L} (gen : ∀ g, ∃ u : (σ → Fin p) → L, g = ∑ α, u α ^ p * ∏ i, z i ^ (α i).1)
    (lin : ∀ a b, C (a ^ p * b) = a * C b)
    (mon : ∀ α : σ → Fin p, C (∏ i, h i ^ (α i).1) = if ∀ i, (α i).1 + 1 = p then 1 else 0) (g : L) :
    ∃ u : (σ → Fin p) → L, g = ∑ α, u α ^ p * ∏ i, h i ^ (α i).1 := by
  choose A hA using fun α : σ → Fin p => gen (∏ i, h i ^ (α i).1)
  have key : ∀ c : (σ → Fin p) → L, ∑ α, c α ^ p * ∏ i, h i ^ (α i).1 =
      ∑ β, (Matrix.vecMul c (Matrix.of A)) β ^ p * ∏ i, z i ^ (β i).1 := by
    intro c
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, sum_pow_char, sum_mul, mul_pow]
    rw [sum_comm]
    refine sum_congr rfl fun α _ => ?_
    rw [hA α, mul_sum]
    simp only [mul_assoc]
  have inj : ∀ c, Matrix.vecMul c (Matrix.of A) = 0 → c = 0 := by
    intro c hc
    funext β
    have h0 := key c
    rw [hc] at h0
    simp only [Pi.zero_apply, zero_pow hp.out.ne_zero, zero_mul, sum_const_zero] at h0
    have h1 := congrArg (fun x => C (x * ∏ i, h i ^ (p - 1 - (β i).1))) h0
    simp only [sum_mul, map_sum, zero_mul, map_zero, mul_assoc, lin, ← prod_mul_distrib, ← pow_add] at h1
    rw [sum_eq_single β] at h1
    · have e : ∀ i, (β i).1 + (p - 1 - (β i).1) = p - 1 := fun i => by have := (β i).2; omega
      simp only [e, w905648 mon, mul_one] at h1
      exact h1
    · intro α _ hα
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hα
      have hj' : (α j).1 ≠ (β j).1 := fun e => hj (Fin.ext e)
      have h2 := (α j).2
      have h3 := (β j).2
      rw [w021115 lin mon (fun i => (α i).1 + (p - 1 - (β i).1)) j, mul_zero]
      by_cases hl : (α j).1 + (p - 1 - (β j).1) < p
      · rw [Nat.mod_eq_of_lt hl]; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · simp
  have hd : (Matrix.of A).det ≠ 0 := fun h0 => by
    obtain ⟨v, w573381, w961853⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    exact w573381 (inj v w961853)
  obtain ⟨u, hu⟩ := gen g
  refine ⟨Matrix.vecMul u (Matrix.of A)⁻¹, ?_⟩
  rw [key, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hd), Matrix.vecMul_one]
  exact hu

def w779923 (D : σ → Derivation k L L) (g : L) : σ → L := fun a => D a g
def w553964 (z : σ → L) (v : σ → ℕ) : σ → L := fun a => (z a)⁻¹ * v a
def w892023 (p : ℕ) (z : σ → L) : Set ((σ → L) × (σ → L)) := {w | ∃ (c : L) (v : σ → ℕ) (e : Bool),
  w = ((c ^ p * ∏ i, z i ^ (if e then v i else 0)) • w553964 z v, (if e then 0 else c) • w553964 z v)}

theorem w158829 (z s : σ → L) (v : σ → σ → ℕ) : (Matrix.of fun b => s b • w553964 z (v b)).det =
    (∏ b, s b) * ((∏ a, (z a)⁻¹) * (Matrix.of fun b a => (v b a : L)).det) := by
  rw [← Matrix.det_mul_row, ← Matrix.det_mul_column]
  rfl

theorem w935321 {z : σ → L} {C : L →+ L} (hz : ∀ a, z a ≠ 0) (lin : ∀ a b, C (a ^ p * b) = a * C b)
    (mon : ∀ α : σ → Fin p, C (∏ i, z i ^ (α i).1) = if ∀ i, (α i).1 + 1 = p then 1 else 0)
    (w : σ → (σ → L) × (σ → L)) (hw : ∀ b, w b ∈ w892023 p z) :
    C (Matrix.of fun b => (w b).1).det = (Matrix.of fun b => (w b).2).det := by
  choose c v e hw using hw
  have h0 := hp.out.pos
  simp only [hw, w158829]
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (Matrix.of fun b a => (v b a : L)).det = m :=
    ⟨(Matrix.of fun b a => (v b a : ℤ)).det, by rw [Int.cast_det]; congr 1; ext b a; simp⟩
  set β : σ → ℕ := fun i => ∑ b, if e b then v b i else 0 with hβ
  have e1 : (∏ b, c b ^ p * ∏ i, z i ^ (if e b then v b i else 0)) * ((∏ a, (z a)⁻¹) * (m : L)) =
      m • (((∏ b, c b) * ∏ a, (z a)⁻¹) ^ p * ∏ i, z i ^ (β i + (p - 1))) := by
    have e2 : ∏ a, (z a)⁻¹ = (∏ a, (z a)⁻¹) ^ p * ∏ a, z a ^ (p - 1) := by
      rw [← prod_pow, ← prod_mul_distrib]
      refine prod_congr rfl fun a _ => ?_
      have := hz a
      obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
      rw [Nat.add_sub_cancel, pow_succ', mul_assoc, ← mul_pow, inv_mul_cancel₀ this, one_pow, mul_one]
    rw [prod_mul_distrib, prod_pow, prod_comm, zsmul_eq_mul, mul_pow]
    simp only [prod_pow_eq_pow_sum, pow_add, prod_mul_distrib]
    linear_combination ((∏ b, c b) ^ p * (∏ i, z i ^ β i) * (m : L)) * e2
  rw [hm, e1, map_zsmul, lin, zsmul_eq_mul]
  by_cases he : ∀ b, e b = false
  · simp only [hβ, he, Bool.false_eq_true, ite_false, sum_const_zero, zero_add, w905648 mon]
    ring
  · obtain ⟨b, hb⟩ := not_forall.1 he
    have hb' : e b = true := by simpa using hb
    rw [prod_eq_zero (mem_univ b) (f := fun b => if e b then 0 else c b) (by simp [hb']), zero_mul]
    by_cases hd : ∀ i, p ∣ β i
    · rw [← hm, Matrix.exists_vecMul_eq_zero_iff.1 ⟨fun b => if e b then 1 else 0, fun h => ?_, ?_⟩, zero_mul]
      · funext i
        have := (CharP.cast_eq_zero_iff L p _).2 (hd i)
        simpa [hβ, Matrix.vecMul, dotProduct] using this
      · simpa [hb'] using congrFun h b
    · obtain ⟨j, hj⟩ := not_forall.1 hd
      rw [w021115 lin mon (fun i => β i + (p - 1)) j fun h => hj ⟨(β j + (p - 1)) / p, ?_⟩, mul_zero, mul_zero]
      have := Nat.div_add_mod (β j + (p - 1)) p
      omega

theorem w475123 {z : σ → L} {C : L →+ L} (hz : ∀ a, z a ≠ 0) (lin : ∀ a b, C (a ^ p * b) = a * C b)
    (mon : ∀ α : σ → Fin p, C (∏ i, z i ^ (α i).1) = if ∀ i, (α i).1 + 1 = p then 1 else 0)
    (w : σ → (σ → L) × (σ → L)) (hw : ∀ b, w b ∈ AddSubmonoid.closure (w892023 p z)) :
    C (Matrix.of fun b => (w b).1).det = (Matrix.of fun b => (w b).2).det := by
  refine sub_eq_zero.1 (w248965 (fun w : σ → (σ → L) × (σ → L) => C (Matrix.of fun b => (w b).1).det - (Matrix.of fun b => (w b).2).det)
    (fun w i x y => ?_) _ (fun w hw => sub_eq_zero.2 (w935321 hz lin mon w hw)) w hw)
  have u1 : ∀ x, (Matrix.of fun b => (update w i x b).1) = (Matrix.of fun b => (w b).1).updateRow i x.1 := fun x => by
    ext b a; by_cases e : b = i
    · subst e; simp
    · simp [e]
  have w780697 : ∀ x, (Matrix.of fun b => (update w i x b).2) = (Matrix.of fun b => (w b).2).updateRow i x.2 := fun x => by
    ext b a; by_cases e : b = i
    · subst e; simp
    · simp [e]
  simp only [u1, w780697, Prod.fst_add, Prod.snd_add, Matrix.det_updateRow_add, map_add]
  ring

omit hp in
theorem w631318 (d : Derivation k L L) (c g : L) : d (c ^ p * g) = c ^ p * d g := by
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  simp

section
variable {z : σ → L} {D : σ → Derivation k L L} (dual : ∀ a b, D a (z b) = if a = b then 1 else 0)
  (gen : ∀ g, ∃ u : (σ → Fin p) → L, g = ∑ α, u α ^ p * ∏ i, z i ^ (α i).1)
include dual

omit [Fintype σ] in
theorem w096560 (a : σ) : z a ≠ 0 := fun h => by simpa [h] using dual a a

omit hp in
theorem w519608 (c : L) (v : σ → ℕ) : w779923 D (c ^ p * ∏ i, z i ^ v i) = (c ^ p * ∏ i, z i ^ v i) • w553964 z v := by
  funext a
  have key : ∀ s : Finset σ, D a (∏ i ∈ s, z i ^ v i) = (∏ i ∈ s, z i ^ v i) * ∑ i ∈ s, (z i)⁻¹ * v i * D a (z i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have e : D a (z i ^ v i) = z i ^ v i * ((z i)⁻¹ * v i * D a (z i)) := by
        have := w096560 dual i
        rw [Derivation.leibniz_pow]
        rcases v i with _ | n
        · simp
        · simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, pow_succ]; field_simp
      rw [prod_insert hi, sum_insert hi, Derivation.leibniz, ih, e, smul_eq_mul, smul_eq_mul]
      ring
  simp only [w779923, w553964, w631318, key, dual, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true, mul_assoc]

include gen
omit hp in
theorem w617143 (g : L) : (w779923 D g, 0) ∈ AddSubmonoid.closure (w892023 p z) := by
  obtain ⟨u, rfl⟩ := gen g
  have e : (w779923 D (∑ α : σ → Fin p, u α ^ p * ∏ i, z i ^ (α i).1), (0 : σ → L)) =
      ∑ α : σ → Fin p, (w779923 D (u α ^ p * ∏ i, z i ^ (α i).1), (0 : σ → L)) := by
    refine Prod.ext (funext fun a => ?_) (funext fun a => ?_)
    · simp only [w779923, map_sum, Prod.fst_sum, Finset.sum_apply]
    · simp [Prod.snd_sum]
  rw [e]
  refine sum_mem fun α _ => AddSubmonoid.subset_closure ⟨u α, fun i => (α i).1, true, ?_⟩
  simp [w519608 dual]

theorem w020316 (c t : L) (j : ℕ) (hj : j + 1 < p) : ((c ^ p * t ^ j) • w779923 D t, 0) ∈ AddSubmonoid.closure (w892023 p z) := by
  have hn : ((j + 1 : ℕ) : L) ≠ 0 := fun h => by
    have := Nat.le_of_dvd (by omega) ((CharP.cast_eq_zero_iff L p _).1 h)
    omega
  have hf : ((j + 1 : ℕ) : L) ^ p = ((j + 1 : ℕ) : L) := by rw [← frobenius_def, map_natCast]
  have e : (c ^ p * t ^ j) • w779923 D t = w779923 D ((c / ((j + 1 : ℕ) : L)) ^ p * t ^ (j + 1)) := by
    funext a
    simp only [w779923, w631318]
    rw [Derivation.leibniz_pow, div_pow, hf]
    simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, Pi.smul_apply, w779923]
    field_simp
  rw [e]
  exact w617143 dual gen _

theorem w209388 (g : L) : (g ^ (p - 1) • w779923 D g, w779923 D g) ∈ AddSubmonoid.closure (w892023 p z) := by
  have h0 := hp.out.pos
  have w586492 : w779923 D 0 = 0 := funext fun a => map_zero _
  have hs : ∀ x : L, x ^ p = x ^ (p - 1) * x := fun x => by rw [← pow_succ]; congr 1; omega
  obtain ⟨u, rfl⟩ := gen g
  refine sum_induction _ (fun g => (g ^ (p - 1) • w779923 D g, w779923 D g) ∈ AddSubmonoid.closure (w892023 p z)) (fun a b ha hb => ?_) ?_ fun α _ => ?_
  · by_cases ha0 : a = 0
    · simpa [ha0] using hb
    obtain ⟨t, rfl⟩ : ∃ t, b = a * t := ⟨a⁻¹ * b, by field_simp⟩
    have h1 : ∑ j ∈ range (p - 1), (p - 1).choose j • ((a ^ p * t ^ j) • w779923 D t, (0 : σ → L)) ∈ AddSubmonoid.closure (w892023 p z) :=
      sum_mem fun j hj => nsmul_mem (w020316 dual gen a t j (by have := mem_range.1 hj; omega)) _
    have h2 : (t + 1) ^ (p - 1) = ∑ j ∈ range (p - 1), t ^ j * ((p - 1).choose j : L) + t ^ (p - 1) := by
      rw [add_pow, sum_range_succ]; simp
    have h3 : (t + 1) ^ (p - 1) * (t + 1) = t ^ (p - 1) * t + 1 := by rw [← hs, ← hs, add_pow_char, one_pow]
    convert add_mem (add_mem ha hb) h1 using 1
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · have h4 : ∑ j ∈ range (p - 1), ((p - 1).choose j : L) * (a ^ p * t ^ j * D i t) =
          a ^ p * D i t * ∑ j ∈ range (p - 1), t ^ j * ((p - 1).choose j : L) := by
        rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
      have h5 : (a + a * t) ^ (p - 1) = a ^ (p - 1) * (t + 1) ^ (p - 1) := by rw [← mul_pow]; congr 1; ring
      simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, w779923, smul_eq_mul, map_add,
        Derivation.leibniz]
      simp only [nsmul_eq_mul]
      rw [h4, h5, mul_pow, hs a]
      linear_combination (a ^ (p - 1) * D i a) * h3 + (a ^ (p - 1) * a * D i t) * h2
    · simp [Prod.snd_sum, w779923]
  · simp only [w586492, smul_zero]
    exact zero_mem _
  · refine AddSubmonoid.subset_closure ⟨u α ^ p * ∏ i, z i ^ (α i).1, fun i => (α i).1, false, ?_⟩
    simp only [w519608 dual, smul_smul, ← hs, Bool.false_eq_true, ite_false, pow_zero, prod_const_one, mul_one]

theorem w223089 {C : L →+ L} (lin : ∀ a b, C (a ^ p * b) = a * C b)
    (mon : ∀ α : σ → Fin p, C (∏ i, z i ^ (α i).1) = if ∀ i, (α i).1 + 1 = p then 1 else 0) (h : σ → L) (α : σ → Fin p) :
    C ((∏ i, h i ^ (α i).1) * (Matrix.of fun a b => D a (h b)).det) =
      (if ∀ i, (α i).1 + 1 = p then 1 else 0) * (Matrix.of fun a b => D a (h b)).det := by
  have key := w475123 (w096560 dual) lin mon (fun b => (h b ^ (α b).1 • w779923 D (h b), (if (α b).1 + 1 = p then (1 : L) else 0) • w779923 D (h b))) fun b => by
    have h1 := (α b).2
    by_cases e : (α b).1 + 1 = p
    · have e' : (α b).1 = p - 1 := by omega
      rw [ite_eq_left e, one_smul, e']
      exact w209388 dual gen _
    · have := w020316 dual gen 1 (h b) (α b).1 (by omega)
      rwa [ite_eq_right e, zero_smul, ← one_mul (h b ^ (α b).1), ← one_pow p]
  have e : ∀ s : σ → L, (Matrix.of fun b => s b • w779923 D (h b)).det = (∏ b, s b) * (Matrix.of fun a b => D a (h b)).det := fun s => by
    rw [← Matrix.det_mul_row, ← Matrix.det_transpose]
    rfl
  simp only [e] at key
  rw [key, Fintype.prod_boole]
end

end w740347.w196953.w293400
