import P.M67650

set_option autoImplicit false
noncomputable section
namespace w581521.w608183.w421579
open Matrix Polynomial
open L (w954675)
open E (w870640)
open w926680 (w871141)

theorem w370507 {R : Type} [Ring R] {e k d : R} (a : e * k = k * e) (b : e * d = d * e) (c : k * (1 - e) = 1 - e)
    (h : e * (d * k) = e * (k * d) ∨ d * k * e = k * d * e) : d * k = k * d := by
  have p : e * (d * k) = d * k * e := by rw [← mul_assoc, b, mul_assoc, a, mul_assoc]
  have q : e * (k * d) = k * d * e := by rw [← mul_assoc, a, mul_assoc, b, mul_assoc]
  rw [p, q, or_self] at h
  calc d * k = d * (k * (1 - e)) + d * k * e := by noncomm_ring
    _ = k * (1 - e) * d + k * (e * d) := by rw [c, h, b, mul_sub, sub_mul, b, mul_one, one_mul, mul_assoc]
    _ = k * d := by noncomm_ring
theorem w022505 {u : ℂ} {c : ℕ} (u0 : u ≠ 0) (h : ∀ k, 0 < k → k ≤ 2 * c → u ^ k ≠ 1) : Set.InjOn (fun i : ℤ => u ^ i) (Set.Icc (-c) c) := by
  have p : ∀ i ∈ Set.Icc (-c : ℤ) c, ∀ j ∈ Set.Icc (-c : ℤ) c, u ^ i = u ^ j → ¬ i < j := fun i a j b e n =>
    h (j - i).toNat (by omega) (by have := a.1; have := b.2; omega) (by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_sub₀ u0, e, div_self (zpow_ne_zero _ u0)])
  exact fun i a j b e => le_antisymm (not_lt.1 (p j b i a e.symm)) (not_lt.1 (p i a j b e))
theorem w968726 {l : ℕ} [Fact l.Prime] {a : ℤ} {q : ℕ} (h : a ∣ q) (q0 : 0 < q) : 0 < ‖(a : ℚ_[l])‖ ∧ ‖(a : ℚ_[l])‖⁻¹ ≤ ‖(q : ℚ_[l])‖⁻¹ := by
  obtain ⟨k, e⟩ := h
  have p : 0 < ‖(q : ℚ_[l])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 q0.ne')
  have : ‖(q : ℚ_[l])‖ ≤ ‖(a : ℚ_[l])‖ := by
    rw [← Int.cast_natCast, e, Int.cast_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one _)
  exact ⟨p.trans_le this, inv_anti₀ p this⟩

variable {D D₁ : w063846} {F : w870640} {ε : w427199 D.n ℂ} {q : ℕ} (b : w708367 D D₁ F ε q) {l : ℕ} [Fact l.Prime] (v : v921748 l) {a : Type}
def w456816 (y : w295602 D₁.n ℚ_[l]) : w295602 D.n ℂ := b.J' *ᵥ (v.κ ∘ y)
def w287700 (A : w427199 D₁.n ℚ_[l]) (A₀ : w427199 D.n ℂ) : Prop := b.J' * A.map v.κ = A₀ * b.J'
def w773707 (y : w295602 D₁.n ℚ_[l]) (y₀ : w295602 D.n ℂ) (F₀ : w870640) : Prop :=
  ∀ σ : w509195, b.J'.map σ *ᵥ (v.κ ∘ y) = 0 ∨ ∃ ρ, v.v821721 ρ ∧ w822690 F₀ σ ρ ∧ b.J'.map σ *ᵥ (v.κ ∘ y) = ρ ∘ y₀
variable {b v} {A B e₁ e : w427199 D₁.n ℚ_[l]} {A₀ B₀ e₀ : w427199 D.n ℂ} {x y h : w295602 D₁.n ℚ_[l]} {y₀ : w295602 D.n ℂ} {F₀ : w870640}
theorem w287700.mul (p : w287700 b v A A₀) (r : w287700 b v B B₀) : w287700 b v (A * B) (A₀ * B₀) := by
  unfold w287700 at *; rw [v817012, ← Matrix.mul_assoc, p, Matrix.mul_assoc, r, Matrix.mul_assoc]
theorem w287700.v821038 (p : w287700 b v A A₀) (y : w295602 D₁.n ℚ_[l]) : w456816 b v (A *ᵥ y) = A₀ *ᵥ w456816 b v y := by
  unfold w287700 w456816 at *; rw [v481252, mulVec_mulVec, p, mulVec_mulVec]
theorem w287700.w317477 (p : w287700 b v A A₀) (r : w287700 b v A B₀) : A₀ * ε = B₀ * ε := by
  rw [← b.w403562.1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← p, ← r]
theorem w984810 : w287700 b v 0 0 := by unfold w287700; rw [v674970, Matrix.mul_zero, Matrix.zero_mul]
theorem w607901 {g : w476069 D₁.n} (h : b.w938593 g A₀) : w287700 b v (w733344 l g).1 A₀ := by unfold w287700; rw [w106470, h.2]
theorem w871223 : w456816 b v 0 = 0 := by unfold w456816; rw [v098781, mulVec_zero]
theorem w290835 : w456816 b v (x - y) = w456816 b v x - w456816 b v y := by unfold w456816; rw [w920045, mulVec_sub]
theorem w773707.v836415 (p : w773707 b v y y₀ F₀) {r : ℝ} (w575353 : 0 ≤ r) (h : v080436 v.toVal r y₀) : v080436 (w972854 l) (l ^ q.factorization l * r) y :=
  w106565.1 <| w725504 b w575353 fun σ => by
    rcases p σ with e | ⟨ρ, d, -, e⟩ <;> rw [e]
    exacts [fun i => (map_zero _).trans_le w575353, (w717835 d).2 h]
theorem w773707.w084346 (hε : ε ∈ w481399 D.L ℂ) (p : w773707 b v y y₀ F₀) {c : ℕ} (h : w873665 D.L c y₀) : w873665 D₁.L c y :=
  (w899071 v.κ).1 <| w101756 b hε fun σ => by
    rcases p σ with e | ⟨ρ, -, -, e⟩ <;> rw [e]
    exacts [w267980 c, (w899071 ρ).2 h]
theorem w867304 (hε : ε ∈ w481399 D.L ℂ) (y : w295602 D₁.n ℚ_[l]) : w287700 b v (ad D₁.L ℚ_[l] y) (ad D.L ℂ (w456816 b v y)) := by
  unfold w287700; rw [v620471]; exact hom b hε (.refl ℂ) _
theorem w416056 (hε : ε ∈ w481399 D.L ℂ) {i : ℤ} (m : y ∈ wt D₁.L h i) : w456816 b v y ∈ wt D.L (w456816 b v h) i :=
  w311310 (hom b hε (.refl ℂ) _) ((w097886 v.κ).2 m)
theorem w773707.v062926 (p : w773707 b v y y₀ F₀) (w253539 : y₀ ≠ 0) (f : ∀ i j, y₀ i * y₀ j ∈ F₀) {δ : w476069 D₁.n} (u : b.w938593 δ A₀) {P : ℂ[X]}
    (e : aeval A₀ P = ad D.L ℂ y₀) {k : w872068 D₁.n l} (g : k ∈ G D₁.L ℚ_[l]) (c : (w733344 l δ).1 * k.1 = k.1 * (w733344 l δ).1) : k.1 *ᵥ y = y := by
  have H (K) (g : K ∈ G D₁.L ℂ) (c : K.1 * w871141 δ.1 = w871141 δ.1 * K.1) : K.1 *ᵥ b.J *ᵥ y₀ = b.J *ᵥ y₀ := by
    refine w581521.L.w304938 D₁.mem (K.isUnit.mul_right_cancel ?_)
    rw [← (w306240.1 g).1, b.w403562.2.2.2.2.2.2, ← e, Matrix.mul_assoc b.J, ← w731930 u.2 P, ← Matrix.mul_assoc b.J, ← mul_assoc,
      ← (w306240.1 g).2 _ b.w403562.2.2.2.2.1, mul_assoc, w731930 c P, mul_assoc]
  have c' : k.1.map v.κ * w871141 δ.1 = w871141 δ.1 * k.1.map v.κ := by rw [← w106470 (v := v), ← v817012, ← v817012, c]
  refine w296646 v.κ ?_
  rw [v481252, w141667 b (v.κ ∘ y), mulVec_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rcases p σ with e | ⟨ρ, -, r, e⟩ <;> rw [e]
  · rw [mulVec_zero, mulVec_zero]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 w253539
  have s : ρ ∘ y₀ = (σ (y₀ j) / ρ (y₀ j)) • σ ∘ y₀ := funext fun i => by
    rw [Pi.smul_apply, Function.comp_apply, Function.comp_apply, smul_eq_mul, div_mul_eq_mul_div, ← map_mul, r _ (f j i), map_mul,
      mul_div_cancel_left₀ _ ((_root_.map_ne_zero ρ).2 hj)]
  have : (k.1.map v.κ).map σ.symm *ᵥ b.J *ᵥ y₀ = b.J *ᵥ y₀ := H _ (w498036 (σ.symm : ℂ →+* ℂ) (w498036 v.κ g))
    (show (k.1.map v.κ).map σ.symm * _ = _ * (k.1.map v.κ).map σ.symm by rw [← w085679 σ.symm, ← v817012, ← v817012, c'])
  rw [s, mulVec_smul, mulVec_smul, ← v481252, ← w489005 σ (k.1.map v.κ), ← v481252, this]

variable (t : w873598 b v e₁)
include t
theorem w873598.w292675 (p : e₁ *ᵥ x = x) (r : e₁ *ᵥ y = y) (h : w456816 b v x = w456816 b v y) : x = y := by rw [← p, ← r]; exact t.w291741 h
theorem w873598.w351321 (p : e₁ * A = A) (r : e₁ * B = B) (h : w287700 b v A A₀) (h' : w287700 b v B B₀) (e : A₀ = B₀) : A = B := by
  rw [← p, ← r]; exact t.w618229 (h.trans (e ▸ h'.symm))
theorem w873598.w391106 (p : e₁ *ᵥ y = y) (le : F₀ ≤ F) : w773707 b v y (w456816 b v y) F₀ := fun σ =>
  (t.cases p σ).imp_right fun ⟨ρ, a, c, d⟩ => ⟨ρ, a, fun z m => c z (le m), d⟩
theorem w873598.v858588 (p : e₁ * A = A) {r : ℝ} (w575353 : 0 ≤ r) (h : w779333 v.toVal r (b.J' * A.map v.κ)) : w779333 (w972854 l) (l ^ q.factorization l * r) A :=
  fun i j => (t.w391106 (y := fun i => A i j) (funext fun i => congrFun (congrFun p i) j) le_rfl).v836415 w575353 (fun i => h i j) i
variable (hε : ε ∈ w481399 D.L ℂ)
include hε
theorem w873598.w413722 {i : ℤ} (p : e₁ *ᵥ y = y) (m : w456816 b v y ∈ wt D.L (w456816 b v h) i) : y ∈ wt D₁.L h i :=
  w839319.2 <| t.w292675 (by rw [mulVec_mulVec, t.v990159 hε, ← mulVec_mulVec, p]) (by rw [mulVec_smul, p]) <| by
    rw [(w867304 hε h).v821038, w839319.1 m]; unfold w456816; rw [w921474, mulVec_smul, map_intCast]
theorem w873598.v062926 {g : w872068 D₁.n l} (m : g ∈ G D₁.L ℚ_[l]) (r : w287700 b v g.1 A₀) (p : e₁ *ᵥ y = y) (h : A₀ *ᵥ w456816 b v y = w456816 b v y) :
    g.1 *ᵥ y = y := t.w292675 (by rw [mulVec_mulVec, (w306240.1 m).2 _ (t.v990159 hε), ← mulVec_mulVec, p]) p ((r.v821038 y).trans h)
theorem w873598.v910210 {δ : w476069 D₁.n} (u : b.w938593 δ A₀) {P : ℂ[X]} (e : aeval (ad D.L ℂ (w456816 b v h)) P = A₀) {k : w872068 D₁.n l}
    (g : k ∈ G D₁.L ℚ_[l]) (o : k.1 * (1 - e₁) = 1 - e₁) (f : k.1 *ᵥ h = h) : (w733344 l δ).1 * k.1 = k.1 * (w733344 l δ).1 := by
  refine w370507 ((w306240.1 g).2 _ (t.v990159 hε)) ((w306240.1 (w498036 _ u.1)).2 _ (t.v990159 hε)) o (.inl (t.w618229 ?_))
  have p : b.J' * w871141 δ.1 = b.J' * aeval (ad D₁.L ℂ (v.κ ∘ h)) P := by
    rw [u.2, ← e]; exact (w731930 (hom b hε (.refl ℂ) _) P).symm
  have r : k.1.map v.κ * ad D₁.L ℂ (v.κ ∘ h) = ad D₁.L ℂ (v.κ ∘ h) * k.1.map v.κ := by rw [← v620471, ← v817012, ← v817012, (w306240.1 g).1, f]
  obtain ⟨K, s⟩ : ∃ K : w427199 D.n ℂ, b.J' * k.1.map v.κ = K * b.J' := ⟨_, v387518 b (.refl ℂ) ((w306240.1 (w498036 v.κ g)).2 _ b.w403562.2.2.2.2.1)⟩
  rw [v817012, v817012, w106470, ← Matrix.mul_assoc, ← Matrix.mul_assoc, p, s, Matrix.mul_assoc, Matrix.mul_assoc, p, ← w731930 r P,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, s]
theorem w873598.v685860 {c c' : ℕ} {E E' : w295602 D₁.n ℚ_[l]} {P : Prop} (T : w568236 D.L c e₀ (w456816 b v h) (w456816 b v x) (w456816 b v E) (w456816 b v E') P) (le : c ≤ c')
    (r : w287700 b v e e₀) (w221971 : ε * e₀ = e₀) (he : e₁ * e = e) (hh : e₁ *ᵥ h = h) (hx : e₁ *ᵥ x = x) (hE : e₁ *ᵥ E = E)
    (hF : e₁ *ᵥ E' = E') : w568236 D₁.L c' e h x E E' P := by
  have s1 {y} (h : e *ᵥ y = y) : e₁ *ᵥ y = y := by rw [← h, mulVec_mulVec, he]
  have w807418 {y} (h : e *ᵥ y = y) : e₀ *ᵥ w456816 b v y = w456816 b v y := by rw [← r.v821038, h]
  have up {y} (h : e₁ *ᵥ y = y) (p : e₀ *ᵥ w456816 b v y = w456816 b v y) : e *ᵥ y = y :=
    t.w292675 (by rw [mulVec_mulVec, he]) h ((r.v821038 y).trans p)
  have nz {y} (h : e *ᵥ y = y) (p : w456816 b v y = 0) : y = 0 := t.w292675 (s1 h) (mulVec_zero _) (p.trans w871223.symm)
  have s2 (a) : e₁ * (ad D₁.L ℚ_[l] a * e) = ad D₁.L ℚ_[l] a * e := by rw [← mul_assoc, t.v990159 hε, mul_assoc, he]
  have w624511 (a) : e₁ * (e * a) = e * a := by rw [← mul_assoc, he]
  have e' : e₀ * ε = e₀ := ((isUnit_iff_isUnit_det _).2 (w581521.L.w084195 D.mem).isUnit).mul_left_cancel (by
    rw [← mul_assoc, ← T.w319400.2.1, mul_assoc, ← w622365 hε, ← mul_assoc, ← transpose_mul, w221971])
  refine ⟨⟨t.w351321 (w624511 _) he (r.mul r) r T.w319400.1, w506545 v.κ ?_, fun a p => ⟨t.w351321 (s2 a) (w624511 _) ((w867304 hε a).mul r) (r.mul (w867304 hε a))
      (T.w319400.2.2 _ (w807418 p)).1, fun z => nz p ((T.w319400.2.2 _ (w807418 p)).2 ?_)⟩⟩, ⟨up hh T.mem.1, up hE T.mem.2.1, up hF T.mem.2.2.1,
      t.w351321 (s2 _) (mul_zero _) ((w867304 hε _).mul r) w984810 (by rw [w290835, r.v821038, T.mem.2.2.2.1]),
      fun z => T.mem.2.2.2.2.1 (z ▸ w871223), fun z => T.mem.2.2.2.2.2 (z ▸ w871223)⟩,
    ⟨(t.w391106 hh le_rfl).w084346 hε (w767015 T.w084346.1 le), (t.w391106 hx le_rfl).w084346 hε T.w084346.2.1, t.w413722 hε hx T.w084346.2.2.1, t.w413722 hε hE T.w084346.2.2.2.1,
      t.w413722 hε hF T.w084346.2.2.2.2⟩, fun y i k p m m' n => T.w692204 _ i k (w807418 p) (w416056 hε m) (w416056 hε m') (mt (nz p) n),
    fun n => t.w413722 hε hE (T.one n), fun n => ?_⟩
  · rw [v817012, v817012, w323583, transpose_map]
    refine w785699 b hε fun σ => ?_
    by_cases n : w662836 v F σ
    · obtain ⟨ρ, d, g⟩ := n
      exact ⟨e₀.map ρ, by rw [w288029 b d g, r, v817012, w548210 b.rat.2.1 g], by rw [← w323583 ρ, ← transpose_map, ← v817012, ← v817012, T.w319400.2.1]⟩
    · exact ⟨0, by rw [t.w633296.1 he σ n, Matrix.zero_mul], by simp⟩
  · have := ((w867304 hε a).mul r).w317477 (z ▸ w984810)
    rwa [mul_assoc, e', zero_mul] at this
  · obtain ⟨a1, a2, a3, w560602, m, w531508⟩ := T.two n
    exact ⟨up hx a1, t.w413722 hε hE a2, t.w413722 hε hF a3, t.w292675 (by rw [mulVec_mulVec, t.v990159 hε, ← mulVec_mulVec, hF]) hx
      (((w867304 hε E).v821038 E').trans w560602), m, fun y i p w n => w531508 _ i (w807418 p) (w416056 hε w) (mt (nz p) n)⟩
end w581521.w608183.w421579
