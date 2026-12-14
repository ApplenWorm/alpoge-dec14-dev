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

private theorem w540808 [DecidableEq σ] {a : σ} {l : List σ} (hl : l.Nodup) {u : σ → X}
    (hu : ∀ i ∈ l, i ≠ a → u i = 0) :
    (l.map u).foldr (· ⊞₂ ·) 0 = if a ∈ l then u a else 0 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.foldr_cons, List.mem_cons]
    rw [ih hl.2 fun i hi => hu i (List.mem_cons_of_mem b hi)]
    by_cases hb : b = a
    · subst hb; simp [hl.1]
    · rw [hu b (List.mem_cons_self) hb, w305512]
      simp [Ne.symm hb]

theorem w660159 {s : Finset σ} {u v : σ → X} (h : ∀ i ∈ s, u i = v i) :
    w381257 s u = w381257 s v := by
  unfold w381257
  rw [List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]

theorem w853008 [DecidableEq σ] {a b : σ} (h : a ≠ b) (u : σ → X) :
    w381257 {a, b} u = u a ⊞₂ u b := by
  have hlen : ({a, b} : Finset σ).toList.length = 2 := by simp [Finset.card_pair h]
  have hnd := ({a, b} : Finset σ).nodup_toList
  have hmem : ∀ x, x ∈ ({a, b} : Finset σ).toList ↔ x = a ∨ x = b := by simp
  unfold w381257
  match ({a, b} : Finset σ).toList, hlen, hnd, hmem with
  | [x, y], _, hnd, hmem =>
    have hxy : x ≠ y := by simpa using hnd
    have hx := (hmem x).1 (by simp)
    have hy := (hmem y).1 (by simp)
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, w360789]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all [w661912]

theorem w540025 (u : Fin 2 → X) : w381257 Finset.univ u = u 0 ⊞₂ u 1 := by
  rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]
  exact w853008 (by decide) u

theorem w131576 {s : Finset σ} {u : σ → X} (h : ∀ i ∈ s, u i = 0) : w381257 s u = 0 := by
  rw [w660159 (v := fun _ => 0) h, w381257]
  induction s.toList <;> simp_all [w360789]

theorem w191323 {s : Finset σ} {a : σ} (ha : a ∈ s) {u : σ → X}
    (hu : ∀ i ∈ s, i ≠ a → u i = 0) : w381257 s u = u a := by
  classical
  rw [w381257, w540808 s.nodup_toList fun i hi => hu i (Finset.mem_toList.1 hi),
    if_pos (Finset.mem_toList.2 ha)]

theorem w062227.w573246 {𝒦 : Set X} (h : w062227 𝒦) {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦)
    (hc : c ∈ 𝒦) (hd : d ∈ 𝒦) : (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  rw [h.v084743 ha hb (h.box c hc d hd), ← h.v084743 hb hc hd, w661912 b c,
    h.v084743 hc hb hd, ← h.v084743 ha hc (h.box b hb d hd)]

theorem w761187 {𝒦 : Set X} (h : w062227 𝒦) {s : Finset σ} {u v : σ → X}
    (hu : ∀ i ∈ s, u i ∈ 𝒦) (w573381 : ∀ i ∈ s, v i ∈ 𝒦) :
    w381257 s u ⊞₂ w381257 s v = w381257 s fun i => u i ⊞₂ v i := by
  classical
  have hc : w848504 𝒦 := ⟨h.zero, h.smul, h.box⟩
  induction s using Finset.induction_on with
  | empty => simp [w381257, w360789]
  | insert a s ha ih =>
    have hs := fun {w : σ → X} (hw : ∀ i ∈ insert a s, w i ∈ 𝒦) i (hi : i ∈ s) =>
      hw i (Finset.mem_insert_of_mem hi)
    have ha' := Finset.mem_insert_self a s
    rw [w665105 h ha hu, w665105 h ha w573381,
      w665105 h ha fun i hi => h.box _ (hu i hi) _ (w573381 i hi),
      w062227.w573246 h (hu a ha') (hc.w381257 (hs hu)) (w573381 a ha') (hc.w381257 (hs w573381)),
      ih (hs hu) (hs w573381)]

theorem w319931 (ξ x : X) : w530770 ξ (x ⊞₂ ξ) = w530770 ξ x + w225675 ξ ^ 2 := by
  rw [w661912, w530770, w909958, w809199]
  ring

theorem w430003 {n n' x y : X} (h : n ⊞₂ n' = 0) (hx : w530770 x n = 0 ∧ w530770 x n' = 0)
    (hy : w530770 y n = 0 ∧ w530770 y n' = 0) : w530770 (x ⊞₂ y) n = 0 ∧ w530770 (x ⊞₂ y) n' = 0 := by
  have e1 := w828581 n x y; have e2 := w828581 n' x y; have w694113 := w828581 (x ⊞₂ y) n n'
  rw [h, w087532] at w694113
  simp only [w044525 n, w044525 n'] at e1 e2
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem w103199 (u : ℕ → X) (N : ℕ) : (N + 1) * w225675 (w199037 u N) ≤ w225675 (w502595 u (N + 1)) := by
  have self := (w142297 _ _ u
    (fun _ _ => by positivity : ∀ i ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1))
    (by simp; field_simp : ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1)).2
  change ∑ i ∈ _, 1 / (N + 1 : ℝ) * w530770 (u i) (w199037 u N) = w225675 (w199037 u N) ^ 2 at self
  have up := (w172238 (w199037 u N) u (N + 1)).trans ((le_abs_self _).trans (w248048 _ _))
  rw [← Finset.mul_sum, one_div, inv_mul_eq_iff_eq_mul₀ (by positivity)] at self
  simp only [w044525 (w199037 u N), self] at up
  rcases (w603083 (w199037 u N)).eq_or_lt with z | z
  · rw [← z, mul_zero]; exact w603083 _
  · nlinarith

theorem w745482 {ξ : X} {P N : ℕ → X} (w224517 : ∀ i, N i ⊞₂ P i = 0)
    (hξ : ∀ i, w530770 ξ (N i) = 0 ∧ w530770 ξ (P i) = 0)
    (hN : ∀ i i', i' ≠ i → w530770 (N i') (N i) = 0 ∧ w530770 (N i') (P i) = 0) {C : ℝ}
    (hC : ∀ i, w225675 (N i) ^ 2 = C) (n : ℕ) :
    w225675 (w199037 (fun i => ξ ⊞₂ N i) n) ^ 2 ≤ w225675 ξ ^ 2 + C / (n + 1) ∧
      dist (w199037 (fun i => ξ ⊞₂ N i) n) ξ ^ 2 ≤ C / (n + 1) := by
  set w : ℕ → X := fun i => ξ ⊞₂ N i with hw
  have par : ∀ {i x}, w530770 x (N i) = 0 ∧ w530770 x (P i) = 0 → w903466.w478944 (N i) (P i) x := fun hx => by
    rw [w903466.w478944, hx.1, hx.2, add_zero]
  have step : ∀ m, (∀ i, m ≤ i → w530770 (w502595 w m) (N i) = 0 ∧ w530770 (w502595 w m) (P i) = 0) ∧
      w530770 ξ (w502595 w m) = m * w225675 ξ ^ 2 ∧ w225675 (w502595 w m) ^ 2 = m ^ 2 * w225675 ξ ^ 2 + m * C := by
    intro m
    induction m with
    | zero => simp [w502595]
    | succ m ih =>
      obtain ⟨o, a, b⟩ := ih
      have q := w430003 (w224517 m) (o m le_rfl) (hξ m)
      have e : w502595 w (m + 1) = w502595 w m ⊞₂ ξ ⊞₂ N m := by
        rw [w502595, hw, w903466.w478944.v084743 (w224517 m) (par (o m le_rfl)) (par (hξ m))]
      refine ⟨fun i hi => ?_, ?_⟩
      · rw [e]
        exact w430003 (w224517 i) (w430003 (w224517 i) (o i (by omega)) (hξ i)) (hN i m (by omega))
      rw [e, w903466.w478944.w828581 (w224517 m) (par q) (par (hξ m)), w319931, (hξ m).1, w909958,
        w909958, q.1, hC, w044525 _ ξ, a, b]
      push_cast
      constructor <;> ring
  have pos : (0 : ℝ) < n + 1 := by positivity
  have h₁ : w225675 (w199037 w n) ^ 2 ≤ w225675 ξ ^ 2 + C / (n + 1) := by
    have sq := pow_le_pow_left₀ (mul_nonneg pos.le (w603083 _)) (w103199 w n) 2
    rw [(step (n + 1)).2.2, mul_pow] at sq
    push_cast at sq
    rw [add_div' _ _ _ pos.ne', le_div_iff₀ pos]
    nlinarith
  have low := (w270718 w n).1 ξ
  have w038678 : ∀ i, w530770 (w i) ξ = w225675 ξ ^ 2 := fun i => by
    show w530770 (ξ ⊞₂ N i) ξ = _
    rw [w044525, w661912, w319931, (hξ i).1, zero_add]
  simp only [w038678, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at low
  push_cast at low
  rw [mul_div_cancel_left₀ _ pos.ne'] at low
  exact ⟨h₁, by rw [v758105]; linarith⟩

theorem w632751 {u v : ℕ → X} {N : ℕ} (h : ∀ i ≤ N, u i = v i) : w199037 u N = w199037 v N := by
  have := (w270718 u N).2.2.1 v
  rw [Finset.sum_eq_zero fun i hi => by rw [h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)),
    dist_self], zero_div] at this
  exact dist_le_zero.1 this

end Cone

section Ray

variable {K : Type} [Field K] {M M' : w322504.{0} K}

theorem w047611 {a a' x : M.F} (h : w560912.w880964 a a') (hx : w560912.w746031 a a' x) :
    w903466.w478944 a a' x :=
  h.w083920.1 hx

theorem w309608 {a a' : M.F} (h : w560912.w880964 a a') : w560912.w880964 a' a :=
  h.symm

theorem w543049 {a a' : M.F} (h : w560912.w880964 a a') : w848504 {x | w560912.w746031 a a' x} :=
  ⟨by simpa using h.w426290 h.w472739 0, fun c x hx => h.w426290 hx c,
    fun x hx y hy => h.w867545 hx hy⟩

theorem w269777 (Ξ x : M.F) : w623087 Ξ x x :=
  w922032 (t := 0) rfl

theorem w773520 {Ξ x y : M.F} (h : w623087 Ξ x y) : w623087 Ξ y x :=
  (w226878 Ξ y x).trans h

theorem w503970 {Ξ x y z : M.F} (h : w623087 Ξ x y) (h' : w623087 Ξ y z) : w623087 Ξ x z := by
  have := w436754 Ξ x y z
  rw [show w831518 Ξ x y = 0 from h, show w831518 Ξ y z = 0 from h', add_zero] at this
  exact le_antisymm this (w794165 Ξ x z)

theorem w266286 {Ξ x y : M.F} (h : w623087 Ξ x y) (c : ℝ≥0) : w623087 Ξ (c • x) (c • y) := by
  show w831518 Ξ (c • x) (c • y) = 0
  rw [w550239, show w831518 Ξ x y = 0 from h, mul_zero]

theorem w036308 {Ξ x y : M.F} {w264715 x' y' : M'.F}
    (h : ∀ t : ℝ≥0, dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ) ≤ dist (x' ⊞₂ t • w264715) (y' ⊞₂ t • w264715)) :
    w831518 Ξ x y ≤ w831518 w264715 x' y' := by
  unfold w831518
  exact le_ciInf fun t => (ciInf_le ⟨0, by rintro _ ⟨s, rfl⟩; exact dist_nonneg⟩ t).trans (h t)

end Ray

section Model

variable {K : Type} [Field K] {W : w058570 K} {Γ Δ Θ : Type}

theorem w078698 {I : Finset v642603} {y : W.M.F} : (w036615.v114596 I).w662836 y ↔ w964890 I y := by
  simp [w036615.w662836, w036615.v114596]

theorem w673262 {I : Finset v642603} {y : W.M.F} : (w036615.v114596 I).w932892 W y ↔ w117804 W I y := by
  simp [w036615.w932892, w036615.v114596]

theorem w953222 (I : Finset v642603) : (w036615.v114596 I).v480196 W = w457746 W I := by
  simp [w036615.v480196, w036615.v114596]

theorem w765380 (g : w328301) {I J : Finset v642603} (h : Disjoint I J) :
    (w036615.mk g (I ∪ J)).v265048 ⟨g, I⟩ ⟨g, J⟩ :=
  ⟨g, I, J, h, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem w670696 {X : Type} [MulAction w328301 X] {B : w036615} {y : X} (hy : B.w662836 y) {γ : w328301}
    (h₁ : ∀ ω, B.v910903 (γ.1 ω) ω) (h₂ : ∀ a b, B.w511153 a b → B.w511153 (γ.1 a) (γ.1 b)) :
    γ • y = y := by
  obtain ⟨J, w513829⟩ := (B.g⁻¹ * γ * B.g).2
  have w876644 : Renaming (B.g⁻¹ * γ * B.g).1 (J \ B.I) := by
    refine ⟨fun ω => funext fun n => ?_, fun ω ω' e => funext fun n => ?_⟩
    · by_cases hn : n.1 ∈ B.I
      · simpa using congrFun (h₁ (B.g.1 ω)) ⟨n.1, hn⟩
      · exact congrFun (w513829.1 ω) ⟨n.1, fun w513829 => n.2 (Finset.mem_sdiff.2 ⟨w513829, hn⟩)⟩
    · obtain ⟨w273250, hnI⟩ := Finset.mem_sdiff.1 n.2
      let ω₁ : w131897 := fun m => if m ∈ B.I then ω' m else ω m
      have e₁ := congrFun (h₂ (B.g.1 ω) (B.g.1 ω₁) (funext fun m => by simp [ω₁, m.2]))
        ⟨n.1, hnI⟩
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
  (w036615.w224517 B).w083920.1 (w036615.w626181 h)

omit [W.IsDense] in
theorem v431133 (B : w036615) : B.v480196 W ⊞₂ B.top W = 0 :=
  (w661912 _ _).trans (w036615.w224517 B)

omit [W.IsDense] in
private theorem w438976 (x : W.M.F) : w848504 (Set.range fun c : ℝ≥0 => c • x) where
  zero := ⟨0, w903466.v720974 x⟩
  smul := by rintro c _ ⟨a, rfl⟩; exact ⟨c * a, mul_smul c a x⟩
  box := by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a + b, (w224828 a b x).symm⟩

theorem w437832 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') {x y u : W.M.F} (hN : w521195 x)
    (hx : v050344 Z x) (hy : v050344 Z' y) (hu : v050344 Z' u) : w530770 (x ⊞₂ y) u = w530770 y u := by
  obtain ⟨B, hB, hB'⟩ := h.w503276
  have := (w243425 (w438976 x) (w036615.w980889 B).1
    (by rintro _ ⟨c, rfl⟩ z hz; rw [w126598, w887121 hN (hx.on hB) hz, mul_zero]) ⟨1, rfl⟩
    ⟨0, rfl⟩ (hy.v187697 hB') (hu.v187697 hB')).2.1
  simpa using this

theorem w623948 {I J : Finset v642603} (hd : Disjoint J I) {Ξ w801444 x y : W.M.F} (hN : w521195 w801444)
    (h₂ : w964890 J w801444) (w943557 : w964890 I Ξ) (hx : w964890 I x) (hy : w964890 I y) :
    w831518 (Ξ ⊞₂ w801444) x y = w831518 Ξ x y := by
  have c := fun (t : ℝ≥0) {z w : W.M.F} (hz : w964890 I z) (hw : w964890 I w) =>
    w890365 (B := w036615.v114596 J) (hN.smul t) (w078698.2 ((w070183 J).1.smul t _ h₂))
      (w673262.2 (hz.v187697 hd)) (w673262.2 (hw.v187697 hd))
  have hI : ∀ (t : ℝ≥0) {z}, w964890 I z → w964890 I (z ⊞₂ t • Ξ) := fun t _ hz =>
    (w070183 I).1.box _ hz _ ((w070183 I).1.smul t _ w943557)
  have key : ∀ (t : ℝ≥0) z, w964890 I z → z ⊞₂ t • (Ξ ⊞₂ w801444) = t • w801444 ⊞₂ (z ⊞₂ t • Ξ) :=
    fun t z hz => by
      rw [w658576, w661912 z, w661912 (t • Ξ), ← (c t ((w070183 I).1.smul t _ w943557) hz).2,
        w661912 z]
  unfold w831518
  exact iInf_congr fun t => by rw [key t x hx, key t y hy]; exact (c t (hI t hx) (hI t hy)).1

end Model

end w357961.w080701.w352282
