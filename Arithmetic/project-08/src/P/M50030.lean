module

public import P.M80661

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w352282
open w903466 v767560

section Cone
variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {σ : Type}

theorem w660159 {s : Finset σ} {u v : σ → X} (h : ∀ i ∈ s, u i = v i) : w381257 s u = w381257 s v := by
  rw [w381257, w381257, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]

theorem w853008 [DecidableEq σ] {a b : σ} (h : a ≠ b) (u : σ → X) : w381257 {a, b} u = u a ⊞₂ u b := by
  have perm : ({a, b} : Finset σ).toList.Perm [a, b] := by
    simpa using Finset.toList_insert (s := {b}) (a := a) (by simpa using h)
  rcases List.perm_pair.1 perm with e | e <;> simp [w381257, e, w661912 (u b)]

theorem w540025 (u : Fin 2 → X) : w381257 Finset.univ u = u 0 ⊞₂ u 1 :=
  w853008 (a := (0 : Fin 2)) (b := 1) (by simp) u

theorem w131576 {s : Finset σ} {u : σ → X} (h : ∀ i ∈ s, u i = 0) : w381257 s u = 0 :=
  w848504.w381257 (𝒦 := {0}) ⟨rfl, by simp, by simp⟩ h

theorem w191323 {s : Finset σ} {a : σ} (ha : a ∈ s) {u : σ → X} (hu : ∀ i ∈ s, i ≠ a → u i = 0) :
    w381257 s u = u a := by
  classical
  have flat : w062227 (Set.range fun c : ℝ≥0 => c • u a) := by
    refine ⟨⟨0, w903466.v720974 _⟩, ?_, ?_, ?_⟩
    · rintro c _ ⟨b, rfl⟩; exact ⟨c * b, mul_smul _ _ _⟩
    · rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩; exact ⟨b + c, (w224828 _ _ _).symm⟩
    · rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩ z -
      rw [w224828, w659468, w659468, w659468, NNReal.coe_add, add_mul]
  rw [← Finset.insert_erase ha, w665105 flat (Finset.notMem_erase a s),
    w131576 fun i hi => hu i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi), w360789]
  intro i hi
  rcases eq_or_ne i a with rfl | w713276
  · exact ⟨1, one_smul _ _⟩
  · rw [hu i (by rwa [Finset.insert_erase ha] at hi) w713276]; exact flat.zero

theorem w062227.w573246 {𝒦 : Set X} (h : w062227 𝒦) {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦) (hc : c ∈ 𝒦)
    (hd : d ∈ 𝒦) : (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  rw [h.v084743 ha hb (h.box _ hc _ hd), ← h.v084743 hb hc hd, w661912 b c, h.v084743 hc hb hd,
    ← h.v084743 ha hc (h.box _ hb _ hd)]

theorem w761187 {𝒦 : Set X} (h : w062227 𝒦) {s : Finset σ} {u v : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (w573381 : ∀ i ∈ s, v i ∈ 𝒦) : w381257 s u ⊞₂ w381257 s v = w381257 s fun i => u i ⊞₂ v i := by
  classical
  have cone : w848504 𝒦 := ⟨h.zero, h.smul, h.box⟩
  induction s using Finset.induction_on with
  | empty => simp [w381257]
  | insert a s ha ih =>
    have hu' := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hv' := fun i hi => w573381 i (Finset.mem_insert_of_mem hi)
    rw [w665105 h ha hu, w665105 h ha w573381, w665105 h ha fun i hi => h.box _ (hu i hi) _ (w573381 i hi),
      ← ih hu' hv', w062227.w573246 h (hu a (by simp)) (cone.w381257 hu') (w573381 a (by simp)) (cone.w381257 hv')]

theorem w319931 (ξ x : X) : w530770 ξ (x ⊞₂ ξ) = w530770 ξ x + w225675 ξ ^ 2 := by
  have h₁ := w809199 x ξ
  have h₂ := w809199 ξ x
  rw [w661912 ξ x] at h₂
  rw [w530770, h₂, w909958, w044525 x]
  ring

theorem w430003 {n n' x y : X} (h : n ⊞₂ n' = 0) (hx : w530770 x n = 0 ∧ w530770 x n' = 0) (hy : w530770 y n = 0 ∧ w530770 y n' = 0) :
    w530770 (x ⊞₂ y) n = 0 ∧ w530770 (x ⊞₂ y) n' = 0 := by
  have h₁ := w828581 n x y
  have h₂ := w828581 n' x y
  have h₃ := w677269 h (x ⊞₂ y)
  simp only [w044525 n, w044525 n', hx.1, hx.2, hy.1, hy.2] at h₁ h₂
  constructor <;> linarith

theorem w103199 (u : ℕ → X) (N : ℕ) : (N + 1) * w225675 (w199037 u N) ≤ w225675 (w502595 u (N + 1)) := by
  have pos : (0 : ℝ) < N + 1 := by positivity
  have h₁ := (w142297 (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) u (fun _ _ => by positivity)
    (by simp; field_simp)).2
  rw [← Finset.mul_sum] at h₁
  change _ * ∑ i ∈ _, w530770 (u i) (w199037 u N) = w225675 (w199037 u N) ^ 2 at h₁
  simp only [w044525 _ (w199037 u N)] at h₁
  have h₂ := (w172238 (w199037 u N) u (N + 1)).trans (le_abs_self _ |>.trans (w248048 _ _))
  rcases (w603083 (w199037 u N)).eq_or_lt with e | lt
  · rw [← e, mul_zero]; exact w603083 _
  · refine le_of_mul_le_mul_left ?_ lt
    have : ∑ i ∈ Finset.range (N + 1), w530770 (w199037 u N) (u i) = (N + 1) * w225675 (w199037 u N) ^ 2 := by
      rw [← h₁]; field_simp
    nlinarith

theorem w745482 {ξ : X} {P N : ℕ → X} (w224517 : ∀ i, N i ⊞₂ P i = 0) (hξ : ∀ i, w530770 ξ (N i) = 0 ∧ w530770 ξ (P i) = 0)
    (hN : ∀ i i', i' ≠ i → w530770 (N i') (N i) = 0 ∧ w530770 (N i') (P i) = 0) {C : ℝ} (hC : ∀ i, w225675 (N i) ^ 2 = C)
    (n : ℕ) : w225675 (w199037 (fun i => ξ ⊞₂ N i) n) ^ 2 ≤ w225675 ξ ^ 2 + C / (n + 1) ∧
      dist (w199037 (fun i => ξ ⊞₂ N i) n) ξ ^ 2 ≤ C / (n + 1) := by
  have par : ∀ {i x}, w530770 x (N i) = 0 ∧ w530770 x (P i) = 0 → w903466.w478944 (N i) (P i) x := fun hx => by
    rw [w903466.w478944, hx.1, hx.2, add_zero]
  have sum : ∀ m, (∀ i ≥ m, w530770 (w502595 (fun i => ξ ⊞₂ N i) m) (N i) = 0 ∧
      w530770 (w502595 (fun i => ξ ⊞₂ N i) m) (P i) = 0) ∧ w530770 ξ (w502595 (fun i => ξ ⊞₂ N i) m) = m * w225675 ξ ^ 2 ∧
      w225675 (w502595 (fun i => ξ ⊞₂ N i) m) ^ 2 = m ^ 2 * w225675 ξ ^ 2 + m * C := by
    intro m
    induction m with
    | zero => simp [w502595]
    | succ m ih =>
      obtain ⟨i₁, i₂, i₃⟩ := ih
      have p₁ := w430003 (w224517 m) (i₁ m le_rfl) (hξ m)
      refine ⟨fun i hi => w430003 (w224517 i) (i₁ i (by omega)) (w430003 (w224517 i) (hξ i) (hN i m (by omega))), ?_⟩
      rw [w502595, ← w903466.w478944.v084743 (w224517 m) (par (i₁ m le_rfl)) (par (hξ m)),
        w903466.w478944.w828581 (w224517 m) (par p₁) (par (hξ m)), w319931, w909958, w909958, p₁.1, (hξ m).1,
        w044525 _ ξ, i₂, i₃, hC]
      push_cast
      constructor <;> ring
  have pos : (0 : ℝ) < n + 1 := by positivity
  have h₁ : w225675 (w199037 (fun i => ξ ⊞₂ N i) n) ^ 2 ≤ w225675 ξ ^ 2 + C / (n + 1) := by
    have := pow_le_pow_left₀ (mul_nonneg pos.le (w603083 _)) (w103199 (fun i => ξ ⊞₂ N i) n) 2
    rw [(sum _).2.2, mul_pow] at this
    push_cast at this
    refine le_of_mul_le_mul_left (this.trans_eq ?_) (pow_pos pos 2)
    field_simp
  have h₂ := (w270718 (fun i => ξ ⊞₂ N i) n).1 ξ
  simp only [w044525 _ ξ, w661912 ξ, w319931, (hξ _).1, zero_add, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at h₂
  simp only [w661912 _ ξ] at h₂
  push_cast at h₂
  rw [mul_div_cancel_left₀ _ pos.ne'] at h₂
  exact ⟨h₁, by rw [v758105, w044525]; linarith⟩

theorem w632751 {u v : ℕ → X} {N : ℕ} (h : ∀ i ≤ N, u i = v i) : w199037 u N = w199037 v N := by
  refine dist_le_zero.1 (((w270718 u N).2.2.1 v).trans_eq ?_)
  rw [Finset.sum_eq_zero fun i hi => by rw [h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), dist_self], zero_div]
end Cone

section Ray
variable {K : Type} [Field K] {M M' : w322504.{0} K}

theorem w047611 {a a' x : M.F} (h : w560912.w880964 a a') (hx : w560912.w746031 a a' x) : w903466.w478944 a a' x :=
  (h.w584887 x).1 hx
theorem w309608 {a a' : M.F} (h : w560912.w880964 a a') : w560912.w880964 a' a := (w661912 a' a).trans h
theorem w543049 {a a' : M.F} (h : w560912.w880964 a a') : w848504 {x | w560912.w746031 a a' x} where
  zero := (h.w584887 _).2 (w858241 a a')
  smul c _ hx := (h.w584887 _).2 ((w047611 h hx).smul c)
  box _ hx _ hy := (h.w584887 _).2 (w903466.w478944.box h (w047611 h hx) (w047611 h hy))

theorem w269777 (Ξ x : M.F) : w623087 Ξ x x := w922032 (t := 0) rfl
theorem w773520 {Ξ x y : M.F} (h : w623087 Ξ x y) : w623087 Ξ y x := (w226878 Ξ y x).trans h
theorem w503970 {Ξ x y z : M.F} (h : w623087 Ξ x y) (h' : w623087 Ξ y z) : w623087 Ξ x z :=
  le_antisymm ((w436754 Ξ x y z).trans_eq (by rw [h, h', add_zero])) (w794165 Ξ x z)
theorem w266286 {Ξ x y : M.F} (h : w623087 Ξ x y) (c : ℝ≥0) : w623087 Ξ (c • x) (c • y) := by
  rw [w623087, w550239, h, mul_zero]
theorem w036308 {Ξ x y : M.F} {w264715 x' y' : M'.F}
    (h : ∀ t : ℝ≥0, dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ) ≤ dist (x' ⊞₂ t • w264715) (y' ⊞₂ t • w264715)) :
    w831518 Ξ x y ≤ w831518 w264715 x' y' := ciInf_mono ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ h
end Ray

section Model
variable {K : Type} [Field K] {W : w058570 K} {Γ Δ Θ : Type}

theorem w078698 {I : Finset v642603} {y : W.M.F} : (w036615.v114596 I).w662836 y ↔ w964890 I y := by
  rw [w036615.w662836, w036615.v114596, inv_one, one_smul]
theorem w673262 {I : Finset v642603} {y : W.M.F} : (w036615.v114596 I).w932892 W y ↔ w117804 W I y := by
  rw [w036615.w932892, w036615.v114596, inv_one, one_smul]
theorem w953222 (I : Finset v642603) : (w036615.v114596 I).v480196 W = w457746 W I := one_smul _ _
theorem w765380 (g : w328301) {I J : Finset v642603} (h : Disjoint I J) :
    (w036615.mk g (I ∪ J)).v265048 ⟨g, I⟩ ⟨g, J⟩ := ⟨g, I, J, h, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem w670696 {X : Type} [MulAction w328301 X] {B : w036615} {y : X} (hy : B.w662836 y) {γ : w328301}
    (h₁ : ∀ ω, B.v910903 (γ.1 ω) ω) (h₂ : ∀ a b, B.w511153 a b → B.w511153 (γ.1 a) (γ.1 b)) : γ • y = y := by
  obtain ⟨J, w513829⟩ := (B.g⁻¹ * γ * B.g).2
  have w876644 : Renaming (B.g⁻¹ * γ * B.g).1 (J \ B.I) := by
    refine ⟨fun ω => funext fun n => ?_, fun ω ω' e => funext fun n => ?_⟩
    · by_cases hn : n.1 ∈ B.I
      · simpa using congrFun (h₁ (B.g.1 ω)) ⟨n.1, hn⟩
      · exact congrFun (w513829.1 ω) ⟨n.1, fun w513829 => n.2 (Finset.mem_sdiff.2 ⟨w513829, hn⟩)⟩
    · obtain ⟨w273250, hnI⟩ := Finset.mem_sdiff.1 n.2
      let ω₁ : w131897 := fun m => if m ∈ B.I then ω' m else ω m
      have e₁ := congrFun (h₂ (B.g.1 ω) (B.g.1 ω₁) (funext fun m => by simp [ω₁, m.2])) ⟨n.1, hnI⟩
      have e₂ := congrFun (w513829.2 ω₁ ω' (funext fun m => by
        by_cases hm : m.1 ∈ B.I
        · simp [ω₁, hm]
        · simpa [ω₁, hm] using congrFun e ⟨m.1, Finset.mem_sdiff.2 ⟨m.2, hm⟩⟩)) ⟨n.1, w273250⟩
      exact e₁.trans e₂
  have := hy _ _ w876644 Finset.disjoint_sdiff
  rw [mul_smul, mul_smul, smul_inv_smul] at this
  exact smul_left_cancel _ this

variable [W.IsDense]
theorem w044284 {B : w036615} {y : W.M.F} (h : B.w662836 y) : w903466.w478944 (B.top W) (B.v480196 W) y :=
  w047611 B.w224517 (w036615.w626181 h)
omit [W.IsDense] in
theorem v431133 (B : w036615) : B.v480196 W ⊞₂ B.top W = 0 := w309608 B.w224517

theorem w437832 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') {x y u : W.M.F} (hN : w521195 x) (hx : v050344 Z x)
    (hy : v050344 Z' y) (hu : v050344 Z' u) : w530770 (x ⊞₂ y) u = w530770 y u := by
  simpa using (w986775 h hN (x' := 0) (fun p _ => (w468558 p).le) (by simpa using hN) hx
    (w140289 Z).1.zero hy hu).2.1

theorem w623948 {I J : Finset v642603} (hd : Disjoint J I) {Ξ w801444 x y : W.M.F} (hN : w521195 w801444) (h₂ : w964890 J w801444)
    (w943557 : w964890 I Ξ) (hx : w964890 I x) (hy : w964890 I y) : w831518 (Ξ ⊞₂ w801444) x y = w831518 Ξ x y := by
  refine iInf_congr fun t => ?_
  have on : (w036615.v114596 J).w662836 (t • w801444) := w078698.2 ((w070183 J).1.smul t _ h₂)
  have off : ∀ {z : W.M.F}, w964890 I z → (w036615.v114596 J).w932892 W z := fun hz => w673262.2 (hz.v187697 hd)
  have w234234 := (w070183 I).1.smul t _ w943557
  have e : ∀ {z : W.M.F}, w964890 I z → z ⊞₂ t • (Ξ ⊞₂ w801444) = t • w801444 ⊞₂ (z ⊞₂ t • Ξ) := fun {z} hz => by
    rw [w661912 z (t • Ξ), (w890365 (hN.smul t) on (off w234234) (off hz)).2, w658576, w661912 (t • Ξ), w661912 z]
  rw [e hx, e hy]
  exact (w890365 (hN.smul t) on (off ((w070183 I).1.box _ hx _ w234234))
    (off ((w070183 I).1.box _ hy _ w234234))).1
end Model

end w357961.w080701.w352282
