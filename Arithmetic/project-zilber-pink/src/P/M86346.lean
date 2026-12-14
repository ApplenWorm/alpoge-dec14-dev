import P.M09018

set_option autoImplicit false
noncomputable section
namespace w581521.w608183.w421579
open Matrix Polynomial
open L (w954675)
open E (w870640)
open w926680 (w871141)

theorem w481204 {D D' : w063846} {i : w231743 D D'} {c q : ℕ} {s : w329807 i c q} (τ : w445784 s) :
    ∀ l ∈ τ.𝓛, ∀ ρ, (τ.v l).v821721 ρ → w822690 (s.L ⊓ i.F) ρ (.refl ℂ) → w822690 s.L ρ (.refl ℂ) := by
  intro l m ρ w685942 w412269 z hz
  obtain ⟨a, a1, a0, -, a2, a3⟩ := (τ.pl l m).2.2.2.2.2.2.2.1
  have k := a3 ρ ((τ.v l).iso ρ w685942) (w548210 s.fl.2.2.1 w412269) (w548210 s.fl.2.2.2.2.1 w412269)
    fun x => ⟨fun h => by simpa [Function.comp_def] using w210872 ρ.symm h, w210872 ρ⟩
  obtain ⟨j, w010263⟩ := Function.ne_iff.1 a0
  obtain ⟨st, mem⟩ := s.w022064.1.w779923 c a a1 a2
  replace st : star (a j) = -a j := congrFun st j
  replace k : ρ (a j) = a j := congrFun k j
  have w965372 : star z ∈ s.L := (s.w022064.1.pt.2.2.2.2 starRingAut z hz).1
  have re (y) (m : y ∈ s.L) (e : star y = y) : ρ y = y := w412269 y ⟨m, s.fl.2.1 y m e⟩
  have h1 := re _ (add_mem hz w965372) (by rw [star_add, star_star, add_comm])
  have h2 := re _ (mul_mem (sub_mem hz w965372) (mem j)) (by rw [star_mul', st, star_sub, star_star]; ring)
  rw [map_mul, k, mul_left_inj' w010263, map_sub] at h2
  rw [map_add] at h1
  show ρ z = z
  linear_combination (h1 + h2) / 2

theorem w632206 (hE : w745613) : w868753 := by
  refine fun c₁ => ⟨3, fun D D' D₁ i c q q₁ s τ b δ w δ₀ w269440 hc w585824 w816496 co l m β hβ => ?_⟩
  have sp := w481204 τ l m
  refine ⟨fun ρ d g => sp ρ d fun z m => g z m.2, ?_⟩
  obtain ⟨nd, a0, -⟩ := τ.pl l m
  generalize τ.v l = v at sp
  have T := τ.w504903.ty
  have M := τ.w504903.mem
  have K := s.w451517.1
  have hε := K.fa.2.2.1
  have q0 := b.w910061.2.1
  have pd := s.pd v.toVal (by
    rw [← Nat.cast_mul, ← map_natCast v.κ, v.nm]; exact Padic.norm_natCast_eq_one_iff.2 (l.2.coprime_iff_not_dvd.2 nd))
  have ev {y} (h : i.e *ᵥ y = y) : s.ε *ᵥ y = y := by rw [← h, mulVec_mulVec, K.fa.2.1]
  have ex : s.ε *ᵥ τ.x = τ.x := M.2.2.2.2.elim (fun h => by
    rw [eq_add_of_sub_eq h]; simp only [mulVec_add, mulVec_sub, mulVec_mulVec, K.fa.2.1, K.mu.2.1]) ev
  obtain ⟨e₁, t⟩ : ∃ e₁, w873598 b v e₁ := v047877 b b.w403562.2.2.1 b.rat.2.1
  obtain ⟨e, r, he⟩ := v047877 b (v := v) (A₀ := i.e * b.J') (by rw [← Matrix.mul_assoc, K.fa.2.1])
    (w540095 (fun x y => (s.fl.2.2.1 x y).2) b.rat.2.1)
  replace he := t.w633296.2 he
  replace r : w287700 b v e i.e := r
  have w384715 {y₀} (p : s.ε *ᵥ y₀ = y₀) (g : ∀ j, y₀ j ∈ s.L) : ∃ y, w456816 b v y = y₀ ∧ e₁ *ᵥ y = y :=
    (w864679 b p fun ρ d a => funext fun j => sp ρ d (fun z m => a z m.2) _ (g j)).imp fun y h => ⟨h.1, t.w623557.2 h.2⟩
  have w744206 {y} (h : y ∈ Set.range s.R.z) (j) : y j ∈ s.L := by obtain ⟨k, rfl⟩ := h; exact (s.w022064.1.pr k).2.2.2.1 j
  obtain ⟨st, hL⟩ := s.w022064.1.w779923 c _ M.1 T.w084346.1
  obtain ⟨h, h1, h2⟩ := w384715 (ev T.mem.1) hL
  obtain ⟨x, x1, w838305⟩ := w384715 ex (s.w022064.1.w779923 2 _ M.2.1 T.w084346.2.1).2
  obtain ⟨E, w926895, E2⟩ := w384715 (ev T.mem.2.1) (w744206 M.2.2.1)
  obtain ⟨E', w459039, w367924⟩ := w384715 (ev T.mem.2.2.1) (w744206 M.2.2.2.1)
  obtain ⟨h', H⟩ := lift b (v := v) (s.L ⊓ i.F) (fun σ => ¬ w662836 v i.F σ ∧ w662836 v (s.L ⊓ i.F) σ) inf_le_right s.fl.2.2.2.1
    (fun _ _ g => and_congr (w000855 g).not (w000855 fun z m => g z m.2)) (fun _ _ d => and_congr (w826522 d).not (w826522 d))
    (fun _ => And.right) (ev T.mem.1) fun ρ d a => funext fun j => sp ρ d a _ (hL j)
  have j' : w773707 b v h' τ.h (s.L ⊓ i.F) := fun σ => (em _).symm.imp (H σ).2 fun a =>
    a.2.imp fun ρ p => ⟨p.1, p.2, (H σ).1 a ρ p.1 p.2⟩
  have j : w773707 b v h τ.h (s.L ⊓ i.F) := h1 ▸ t.w391106 h2 inf_le_right
  have Y := t.v685860 hε (c' := c₁) (h := h) (x := x) (E := E) (E' := E') (by rwa [h1, x1, w926895, w459039]) (by omega) r K.fa.2.1 he h2 w838305 E2 w367924
  obtain ⟨t₀, t1, t2, w823203⟩ := tor Y.w084346.2.1 (pow_ne_zero (τ.a l) (Nat.cast_ne_zero.2 l.2.ne_zero : ((l.1 : ℕ) : ℚ_[l]) ≠ 0))
  have l1 : (1 : ℝ) ≤ l.1 := Nat.one_le_cast.2 l.2.pos
  have w747348 : (1 : ℝ) ≤ l.1 ^ q₁.factorization l := one_le_pow₀ l1
  have w462446 {z : ℝ} (h : z ≤ l.1 ^ q₁.factorization l * (l.1 ^ q₁.factorization l * l.1 ^ q₁.factorization l)) : z ≤ l.1 ^ β := by
    rw [← pow_add, ← pow_add] at h; exact h.trans (pow_le_pow_right₀ l1 (by omega))
  have w810407 : (v.ν q)⁻¹ ≤ l.1 ^ q₁.factorization l := by
    rw [← map_natCast v.κ, v.nm, ← w770535 q0, ← Int.cast_natCast q]
    exact (w968726 (Int.natCast_dvd_natCast.2 ((mul_assoc q _ _ ▸ dvd_mul_right q _).trans w269440)) q0).2
  have w067630 {a c'} (p : a ∈ v015092 i.𝔱) (z : w873665 D.L c' a) : v080436 v.toVal (l.1 ^ q₁.factorization l * l.1 ^ q₁.factorization l) a := fun k =>
    (w037137 s.R pd.ok.1 pd.w236842.2.2.1 p z k).trans (mul_self_le_mul_self (inv_nonneg.2 (v.ν.nonneg _)) w810407)
  have w521249 : w779333 v.toVal (l.1 ^ q₁.factorization l) b.J' := w566889 v q0 b.rat.2.2.2.1 (.refl ℂ)
  have w341140 := t.w633296.2 t.2
  have w521924 : w733344 l δ ∈ G D₁.L ℚ_[l] := w498036 _ w816496.1
  have w942977 : w733344 l w ∈ G D₁.L ℚ_[l] := w498036 _ w585824.1
  have u0 : s.u ≠ 0 := left_ne_zero_of_mul_eq_one s.un.2.1
  obtain ⟨P, hP⟩ := w034678 T.w084346.1 co (w022505 u0 s.un.2.2.2) Int.cast
  obtain ⟨Q, hQ⟩ := w034678 T.w084346.1 (fun _ _ => w839319.1) Int.cast_injective.injOn (s.u ^ ·)
  have fx' {y} (p : w773707 b v y τ.h (s.L ⊓ i.F)) {k} (g : k ∈ G D₁.L ℚ_[l]) (c : k ∈ v888293 {(w733344 l δ).1}) : k ∈ v817048 y :=
    w282474.2 (p.v062926 T.mem.2.2.2.2.1 (fun x y => ⟨mul_mem (hL x) (hL y), s.fl.2.1 _ (mul_mem (hL x) (hL y)) (by
      rw [star_mul', show star (τ.h x) = -τ.h x from congrFun st x, show star (τ.h y) = -τ.h y from congrFun st y, neg_mul_neg])⟩) w816496
      (v989340 T.w084346.1 fun i _ y m => (hP i y m).trans (w839319.1 m).symm) g (w524466.1 c))
  refine ⟨t₀, ⟨e₁, e, h, h', x, E, E', t₀, ⟨⟨by have := pd.ok.1.1; omega, ?_⟩, a0⟩, ⟨Y, j'.w084346 hε (w767015 T.w084346.1 (by omega))⟩,
    ⟨fun y p k => w462446 ?_, fun x y => w462446 (t.v858588 he (by positivity) ?_ x y), fun x y => w462446 (t.v858588 w341140 (by positivity) ?_ x y), ?_⟩,
    ⟨t.v990159 hε, w341140, he, w838305, (t.w291741 (y := 0) (((H (.refl ℂ)).2 fun a => a.1 ⟨_, w306792, w396956⟩).trans w871223.symm)).trans (mulVec_zero _)⟩,
    ⟨⟨t1, w163699.2 ?_⟩, fun _ => rfl, fun i y p => by rw [t2 i y p, _root_.zpow_mul, zpow_natCast]⟩,
    w942977, t.w351321 (by rw [← mul_assoc, (w306240.1 w942977).2 _ (t.v990159 hε), mul_assoc, he]) he ((w607901 w585824).mul r) r K.ww.2.1, fun k g =>
      ⟨fun o f => w524466.2 (t.v910210 hε w816496 (P := Q) (h1 ▸ v989340 T.w084346.1 fun i _ y m => (hQ i y m).trans (co i y m).symm) g o (w282474.1 f)),
        fun c => ⟨fx' j g c, fx' j' g c⟩, fun _ c => ?_⟩⟩, rfl, ⟨t.1, r, h1, x1⟩, fun σ n =>
    ⟨t.2 σ n, fun a => (H σ).1 ⟨n, _, w306792, fun z m => a z m.1⟩ _ w306792 fun z m => a z m.1, j' σ⟩⟩
  · obtain ⟨p, p'⟩ := w968726 (l := l) (a := (2 * c₁).factorial * (w825663 D₁.L ℤ).det) (Int.natAbs_dvd_natAbs.1 (by
      rw [Int.natAbs_mul]; exact (mul_assoc q _ _ ▸ dvd_mul_left _ q).trans w269440)) q0
    rw [w770535 q0] at p'
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_det] at p p'
    exact (inv_le_iff_one_le_mul₀ p).1 (p'.trans (pow_le_pow_right₀ l1 (by omega)))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at p
    rcases p with rfl | rfl | rfl
    exacts [j.v836415 (by positivity) (w067630 M.1 T.w084346.1) k, j'.v836415 (by positivity) (w067630 M.1 T.w084346.1) k,
      (t.w391106 w838305 le_rfl).v836415 (by positivity) (x1 ▸ w067630 M.2.1 T.w084346.2.1) k]
  · rw [r]; exact w779333.mul (fun x y => (pd.w236842.1 x y).trans w810407) w521249 (by positivity) (by positivity)
  · rw [t.1]; exact fun x y => (w521249 x y).trans (le_mul_of_one_le_left (by positivity) w747348)
  · rw [inv_mul_cancel]
    exact ⟨fun x y => (w770000 x y).trans (one_le_pow₀ l1), fun x y => (w770000 x y).trans (one_le_pow₀ l1)⟩
  · rintro _ (rfl | rfl) <;> apply w823203
    · rw [(w306240.1 w521924).1, t.v062926 hε w521924 (w607901 w816496) w838305 (by rw [x1, co 0 _ T.w084346.2.2.1, zpow_zero, one_smul])]
    · rw [(w306240.1 w942977).1, t.v062926 hε w942977 (w607901 w585824) w838305 (by rw [x1, w282474.1 (K.ww.2.2.1 _ M.2.1)])]
  · obtain ⟨k₀, g₀, a1, a2⟩ := (hE _ _ _ _ _ b hε).2.2 (.refl ℂ) _ (w498036 v.κ g)
    replace a1 : w287700 b v k.1 k₀.1 := a1
    have := (K.ww.2.2.2.2.2.2.2 k₀ g₀).2 _ T.mem.2.2.2.2.1 T.mem.1 ⟨w524466.2 (w370507 ((w306240.1 g₀).2 _ hε)
      ((w306240.1 K.ww.1).2 _ hε) a2 (.inr (((w607901 w585824).mul a1).w317477 (w524466.1 c.1 ▸ a1.mul (w607901 w585824))))),
      w282474.2 (by rw [← h1, ← a1.v821038, w282474.1 c.2])⟩
    exact w524466.2 (t.w351321 (by rw [← mul_assoc, he]) (by rw [← mul_assoc, (w306240.1 g).2 _ (t.v990159 hε), mul_assoc, he]) (r.mul a1)
      (a1.mul r) (w524466.1 this))
end w581521.w608183.w421579
