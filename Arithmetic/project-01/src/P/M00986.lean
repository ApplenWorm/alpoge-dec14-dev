import P.M90018
import P.M61749
import P.M14486
import P.M50828
import P.M98114
import P.M57956

set_option autoImplicit false
noncomputable section
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace w872523.P.w566169

variable {g : ℕ}

theorem w229953 (a b : w810138.v460876 g ℚ) : w810138.toR (a * b) = w810138.toR a * w810138.toR b := by
  ext i j; simp [w810138.toR, Matrix.mul_apply]

theorem w163262 (a : w810138.v460876 g ℚ) : (w810138.toR a).trace = (a.trace : ℝ) := by
  simp [w810138.toR, Matrix.trace]

theorem w083930 (a b : w810138.v460876 g ℚ) : w810138.toR (a + b) = w810138.toR a + w810138.toR b := by
  ext i j; simp [w810138.toR]

theorem w310661 (r : ℚ) (a : w810138.v460876 g ℚ) : w810138.toR (r • a) = (r : ℝ) • w810138.toR a := by
  ext i j; simp [w810138.toR]

theorem w728202 : w810138.toR (0 : w810138.v460876 g ℚ) = 0 := by
  ext i j; simp [w810138.toR]

theorem w775305 (S : Set (w810138.v460876 g ℚ)) (w : w810138.v460876 g ℚ) (h : ∀ a ∈ S, (w * a).trace = 0) :
    ∀ Z ∈ w810138.w600514 S, (w810138.toR w * Z).trace = 0 := by
  intro Z w512847
  induction w512847 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    change (w810138.toR w * w810138.toR a).trace = 0
    rw [← w229953, w163262, h a ha, Rat.cast_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.trace_add, hx, hy, add_zero]
  | smul c x _ hx => rw [Matrix.mul_smul, Matrix.trace_smul, hx, smul_zero]

theorem v473848 (S : Set (w810138.v460876 g ℚ)) (z : w810138.v460876 g ℚ) (h : ∀ b ∈ S, z * b = b * z) :
    ∀ Y ∈ w810138.w600514 S, Y * w810138.toR z = w810138.toR z * Y := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    change w810138.toR b * w810138.toR z = w810138.toR z * w810138.toR b
    rw [← w229953, ← w229953, h b hb]
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.add_mul, Matrix.mul_add, hx, hy]
  | smul c x _ hx => rw [Matrix.smul_mul, Matrix.mul_smul, hx]

theorem w831843 {𝔩 : w810138.Lie g} {τ : w810138.w300491 g} (hs : τ ∈ w810138.w499241 g) (w217862 : w810138.w522554 𝔩)
    (hc : w810138.w040329 τ ∈ w810138.w398963 𝔩) : w810138.w496948 𝔩 τ :=
  ⟨hs, w217862, fun A hA => ((w810138.w495906 g).2.2 𝔩).2.2.1 _ hc _ ((((w810138.w495906 g).2.2 𝔩).2.1 A).2 hA)⟩

theorem w458269 {𝔩 : w810138.Lie g} {τ : w810138.w300491 g} (hN : w810138.w496948 𝔩 τ) {w : w810138.v460876 g ℚ} (hw : w ∈ 𝔩)
    (h : ∀ a ∈ 𝔩, (w * a).trace = 0) : w = 0 := by
  have h1 := (w810138.w085930 g 𝔩 τ hN).2.1 (w810138.toR w) ((((w810138.w495906 g).2.2 𝔩).2.1 w).2 hw)
    (w775305 (𝔩 : Set (w810138.v460876 g ℚ)) w h)
  ext i j
  have := congrArg (fun M => M i j) h1
  simpa [w810138.toR] using this

theorem v563462 {ι : Type} [Fintype ι] (a : Matrix ι ι ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∃ A : Matrix ι ι ℤ, (d : ℚ) • a = A.map (Int.cast : ℤ → ℚ) := by
  classical
  have hd : ∀ i j, (a i j).den ∣ ∏ p : ι × ι, (a p.1 p.2).den := fun i j =>
    Finset.dvd_prod_of_mem (fun p : ι × ι => (a p.1 p.2).den) (Finset.mem_univ (i, j))
  refine ⟨∏ p : ι × ι, (a p.1 p.2).den, Finset.prod_pos fun p _ => (a p.1 p.2).den_pos,
    Matrix.of fun i j => (((∏ p : ι × ι, (a p.1 p.2).den) / (a i j).den : ℕ) : ℤ) * (a i j).num, ?_⟩
  ext i j
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul]
  have e : ((∏ p : ι × ι, (a p.1 p.2).den : ℕ) : ℚ) =
      (((∏ p : ι × ι, (a p.1 p.2).den) / (a i j).den : ℕ) : ℚ) * (a i j).den := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel (hd i j)]
  rw [e, mul_assoc, mul_comm ((a i j).den : ℚ) (a i j), Rat.mul_den_eq_num, Int.cast_mul, Int.cast_natCast]

theorem v989340 {τ : w810138.w300491 g} (hN : w810138.w496948 (w810138.v804134 τ) τ) (a : w810138.v460876 g ℚ) :
    ∃ n : ℕ, 0 < n ∧ ∃ m ∈ w810138.v804134 τ, ∀ y ∈ w810138.v804134 τ, (((n : ℚ) • a - m) * y).trace = 0 := by
  have P := w810138.w085930 g _ τ hN
  obtain ⟨N, hN'⟩ := P.2.2.1
  obtain ⟨v, w961853, w573381⟩ := (P.2.2.2.1 N).1 hN'
  obtain ⟨d, hd, A, hA⟩ := v563462 a
  have hA' : (d : ℚ) • a = w810138.v886128 A := hA
  obtain ⟨h1, h2⟩ := w573381 A
  refine ⟨N * d, Nat.mul_pos w961853 hd, _, h1, fun y hy => ?_⟩
  rw [Nat.cast_mul, ← smul_smul, hA']
  exact h2 y hy

def w684624 (𝔥 : w810138.Lie g) : Submodule ℚ (w810138.v460876 g ℚ) where
  carrier := {x | ∀ y ∈ 𝔥, x * y = y * x}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    intro y hy
    rw [Matrix.add_mul, Matrix.mul_add, ha y hy, hb y hy]
  zero_mem' := by simp
  smul_mem' := fun r x hx => by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    intro y hy
    rw [Matrix.smul_mul, Matrix.mul_smul, hx y hy]

theorem w034680 (𝔥 : w810138.Lie g) : (w684624 𝔥 : Set (w810138.v460876 g ℚ)) =
    w230523.w568142 (𝔥.toSubmodule : Set (w810138.v460876 g ℚ)) ((⊥ : Submodule ℚ (w810138.v460876 g ℚ)) : Set (w810138.v460876 g ℚ)) := by
  ext x
  show (∀ y ∈ 𝔥, x * y = y * x) ↔ ∀ y ∈ (𝔥.toSubmodule : Set (w810138.v460876 g ℚ)),
    x * y - y * x ∈ ((⊥ : Submodule ℚ (w810138.v460876 g ℚ)) : Set (w810138.v460876 g ℚ))
  simp [sub_eq_zero]

def w481399 (𝔥 : w810138.Lie g) : Submodule ℚ (w810138.v460876 g ℚ) := 𝔥.toSubmodule ⊓ w684624 𝔥

def w476996 (𝔥 : w810138.Lie g) (τ : w810138.w300491 g) : Submodule ℚ (w810138.v460876 g ℚ) where
  carrier := {z | z ∈ w481399 𝔥 ∧ (w810138.w040329 τ * w810138.toR z).trace = 0}
  add_mem' := fun {a b} ha hb =>
    ⟨add_mem ha.1 hb.1, by rw [w083930, Matrix.mul_add, Matrix.trace_add, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨zero_mem _, by rw [w728202, Matrix.mul_zero, Matrix.trace_zero]⟩
  smul_mem' := fun r z hz =>
    ⟨Submodule.smul_mem _ r hz.1, by rw [w310661, Matrix.mul_smul, Matrix.trace_smul, hz.2, smul_zero]⟩

theorem w261069 {𝔥 : w810138.Lie g} {τ : w810138.w300491 g} {z : w810138.v460876 g ℚ} (h : z ∈ w476996 𝔥 τ) :
    z ∈ 𝔥 ∧ (∀ b ∈ 𝔥, z * b = b * z) ∧ (w810138.w040329 τ * w810138.toR z).trace = 0 :=
  ⟨(Submodule.mem_inf.1 h.1).1, (Submodule.mem_inf.1 h.1).2, h.2⟩

def pp (U : Submodule ℚ (w810138.v460876 g ℚ)) : Submodule ℚ (w810138.v460876 g ℚ) where
  carrier := {x | ∀ y ∈ U, (x * y).trace = 0}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    intro y hy
    rw [Matrix.add_mul, Matrix.trace_add, ha y hy, hb y hy, add_zero]
  zero_mem' := by simp
  smul_mem' := fun r x hx => by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    intro y hy
    rw [Matrix.smul_mul, Matrix.trace_smul, hx y hy, smul_zero]

def v036057 (𝔥 : w810138.Lie g) (z : w810138.v460876 g ℚ) (hz : ∀ b ∈ 𝔥, z * b = b * z) : w810138.Lie g where
  carrier := {x | x ∈ 𝔥 ∧ (x * z).trace = 0}
  add_mem' := fun {a b} ha hb =>
    ⟨add_mem ha.1 hb.1, by rw [Matrix.add_mul, Matrix.trace_add, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨zero_mem _, by simp⟩
  smul_mem' := fun r x hx =>
    ⟨𝔥.smul_mem r hx.1, by rw [Matrix.smul_mul, Matrix.trace_smul, hx.2, smul_zero]⟩
  lie_mem' := fun {x y} hx hy => ⟨𝔥.lie_mem hx.1 hy.1, by
    rw [Ring.lie_def, Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.trace_mul_comm y, Matrix.mul_assoc, hz y hy.1, sub_self]⟩

theorem w966972 {𝔥 : w810138.Lie g} {τ : w810138.w300491 g} (hc : w810138.w040329 τ ∈ w810138.w398963 𝔥) {z : w810138.v460876 g ℚ}
    (hz : ∀ b ∈ 𝔥, z * b = b * z) (ht : (w810138.w040329 τ * w810138.toR z).trace = 0) :
    w810138.w040329 τ ∈ w810138.w398963 (v036057 𝔥 z hz) := by
  obtain ⟨T, hT⟩ := ((w810138.w495906 g).1 𝔥.toSubmodule).2
  have e1 : (𝔥 : Set (w810138.v460876 g ℚ)) = {A | ∀ B ∈ (T : Set (w810138.v460876 g ℚ)), (B * A).trace = 0} :=
    Set.ext hT
  have e2 : ((v036057 𝔥 z hz : w810138.Lie g) : Set (w810138.v460876 g ℚ)) =
      {A | ∀ B ∈ insert z (T : Set (w810138.v460876 g ℚ)), (B * A).trace = 0} := by
    ext A
    have hA := hT A
    simp only [LieSubalgebra.mem_toSubmodule] at hA
    show (A ∈ 𝔥 ∧ (A * z).trace = 0) ↔ ∀ B ∈ insert z (T : Set (w810138.v460876 g ℚ)), (B * A).trace = 0
    rw [Set.forall_mem_insert, hA, Matrix.trace_mul_comm A z]
    exact and_comm
  have h1 : w810138.w040329 τ ∈ w810138.w600514 {A | ∀ B ∈ (T : Set (w810138.v460876 g ℚ)), (B * A).trace = 0} := by
    rw [← e1]; exact hc
  rw [(w810138.w495906 g).2.1] at h1
  show w810138.w040329 τ ∈ w810138.w600514 ((v036057 𝔥 z hz : w810138.Lie g) : Set (w810138.v460876 g ℚ))
  rw [e2, (w810138.w495906 g).2.1, Set.forall_mem_insert]
  exact ⟨by rw [Matrix.trace_mul_comm]; exact ht, h1⟩

theorem w610237 {𝔥 : w810138.Lie g} {τ : w810138.w300491 g} (hs : τ ∈ w810138.w499241 g) (hc : w810138.w040329 τ ∈ w810138.w398963 𝔥) :
    ∀ x ∈ w810138.v804134 τ, ∀ z ∈ w476996 𝔥 τ, (x * z).trace = 0 := by
  intro x hx z hz
  obtain ⟨-, w100591, ht⟩ := w261069 hz
  exact (show x ∈ 𝔥 ∧ (x * z).trace = 0 from
    ((w810138.w890549 g).2.2.2.2 τ hs).2 _ (w966972 hc w100591 ht) hx).2

theorem w584330 {𝔥 : w810138.Lie g} {τ : w810138.w300491 g} (hA : w810138.w645496.w033072 𝔥 τ) {a : w810138.v460876 g ℚ} (ha : a ∈ 𝔥) :
    ∃ n : ℕ, 0 < n ∧ ∃ m ∈ w810138.v804134 τ, (n : ℚ) • a - m ∈ w476996 𝔥 τ := by
  have hs := hA.1.1
  have w239012 := (w810138.w890549 g).2.2.2.2 τ hs
  have w194011 := w831843 hs w239012.1.2.1 w239012.1.2.2
  have w807147 := w831843 hs hA.1.2.1 hA.1.2.2
  have le := w239012.2 𝔥 hA.1.2.2
  obtain ⟨n, hn, m, hm, ho⟩ := v989340 w194011 a
  refine ⟨n, hn, m, hm, ?_⟩
  set w := (n : ℚ) • a - m with w721472
  clear_value w
  have hw : w ∈ 𝔥 := by rw [w721472]; exact sub_mem (𝔥.smul_mem _ ha) (le hm)
  have hcz : ∀ b ∈ 𝔥, w * b = b * w := fun b hb => by
    have hl : w * b - b * w ∈ 𝔥 := by
      have := 𝔥.lie_mem hw hb
      rwa [Ring.lie_def] at this
    refine sub_eq_zero.1 (w458269 w807147 hl fun c hc => ?_)
    calc ((w * b - b * w) * c).trace = (w * (b * c - c * b)).trace := by
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.mul_assoc,
            Matrix.mul_assoc, Matrix.trace_mul_comm b, Matrix.mul_assoc]
      _ = 0 := ho _ (hA.2 b hb c hc)
  have w592256 : (w810138.w040329 τ * w810138.toR w).trace = 0 := by
    rw [Matrix.trace_mul_comm]
    exact w775305 (w810138.v804134 τ : Set (w810138.v460876 g ℚ)) w ho _ w239012.1.2.2
  show w ∈ w481399 𝔥 ∧ (w810138.w040329 τ * w810138.toR w).trace = 0
  exact ⟨Submodule.mem_inf.2 ⟨hw, (show ∀ y ∈ 𝔥, w * y = y * w from hcz)⟩, w592256⟩

theorem w626091 {𝔥 : w810138.Lie g} {τ : w810138.w300491 g} (hA : w810138.w645496.w033072 𝔥 τ) :
    w810138.w645496.v512875 (w810138.v804134 τ) = (𝔥.toSubmodule : Set (w810138.v460876 g ℚ)) ∩ (pp (w476996 𝔥 τ) : Set (w810138.v460876 g ℚ)) := by
  have hs := hA.1.1
  have le := ((w810138.w890549 g).2.2.2.2 τ hs).2 𝔥 hA.1.2.2
  have d1 := w610237 (𝔥 := 𝔥) hs hA.1.2.2
  have w807147 := w831843 hs hA.1.2.1 hA.1.2.2
  ext x
  constructor
  · intro hx
    exact ⟨le hx, d1 x hx⟩
  · rintro ⟨hx, hp⟩
    have hx' : x ∈ 𝔥 := hx
    have hp' : ∀ y ∈ w476996 𝔥 τ, (x * y).trace = 0 := hp
    obtain ⟨n, hn, m, hm, hw⟩ := w584330 hA hx'
    have wp : ∀ y ∈ w476996 𝔥 τ, (((n : ℚ) • x - m) * y).trace = 0 := fun y hy => by
      rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, hp' y hy,
        d1 m hm y hy, smul_zero, sub_zero]
    have w579066 : (n : ℚ) • x - m = 0 := by
      refine w458269 w807147 (w261069 hw).1 fun a ha => ?_
      obtain ⟨n', hn', m', hm', hw'⟩ := w584330 hA ha
      have h1 := wp _ hw'
      have h2 : (((n : ℚ) • x - m) * m').trace = 0 := by
        rw [Matrix.trace_mul_comm]; exact d1 m' hm' _ hw
      rw [Matrix.mul_sub, Matrix.trace_sub, h2, sub_zero, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_zero] at h1
      exact h1.resolve_left (by exact_mod_cast hn'.ne')
    have h3 : (n : ℚ) • x ∈ w810138.v804134 τ := by rw [sub_eq_zero.1 w579066]; exact hm
    have := (w810138.v804134 τ).smul_mem ((n : ℚ)⁻¹) h3
    rwa [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hn.ne'), one_smul] at this

end w872523.P.w566169

namespace w872523.P
open w872523.P.w566169

theorem w125672 (rel : w243048) (num : w181703) : w167898 := by
  intro h R X τ 𝔥 hR h4 hA hX
  have hκ : Fintype.card (Fin h ⊕ Fin h) ≤ R := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  obtain ⟨c1, hc1, w617143⟩ := w230523.Z.w267543 (Fin h ⊕ Fin h) R hR hκ
  obtain ⟨c2, w009678, w020316⟩ := w230523.Z.w045014 w230523.v385814 (Fin h ⊕ Fin h) R hR hκ
  have w899077 : ∀ (k c Y : ℕ), c ≤ w299695.E k R → ((Y : ℝ) + 2) ^ c ≤ (w857491 k R Y : ℝ) := fun k c Y hc => by
    simp only [w872523.w857491, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg Y : (0 : ℝ) ≤ Y)]) hc
  have up : ∀ (a b c Y Z : ℕ), a < c → b < c → Y ≤ w857491 b R Z → (w857491 a R Y : ℝ) ≤ (w857491 c R Z : ℝ) :=
    fun a b c Y Z h1 h2 h3 => by exact_mod_cast num.1 a b c R Y Z hR h1 h2 h3
  have w796795 : ∀ a Y : ℕ, (Y : ℝ) ≤ (w857491 a R Y : ℝ) := fun a Y => by
    exact_mod_cast (num.2.1 a R Y hR).1
  have mono : ∀ (U : Set (w810138.v460876 h ℚ)) (Y Z : ℝ), 0 ≤ Y → Y ≤ Z → w230523.v721114 U Y → w230523.v721114 U Z :=
    fun U Y Z h0 h1 hs => (w020316 Y h0).1 U Z h1 hs
  have hs := hA.1.1
  have w684398 : w230523.v721114 ((⊥ : Submodule ℚ (w810138.v460876 h ℚ)) : Set (w810138.v460876 h ℚ)) (X : ℝ) := fun x hx => by
    rw [SetLike.mem_coe, Submodule.mem_bot] at hx
    subst hx; exact zero_mem _
  have sh : w230523.v721114 ((𝔥.toSubmodule : Submodule ℚ (w810138.v460876 h ℚ)) : Set (w810138.v460876 h ℚ)) (X : ℝ) := hX
  have w720962 : w230523.v721114 ((w684624 𝔥 : Submodule ℚ (w810138.v460876 h ℚ)) : Set (w810138.v460876 h ℚ)) (w857491 2 R X : ℝ) := by
    rw [w034680]
    exact mono _ _ _ (by positivity) (w899077 2 c2 X w009678) ((w020316 X (by positivity)).2.2 _ _ sh w684398).2.2
  have w363367 : w230523.v721114 ((w481399 𝔥 : Submodule ℚ (w810138.v460876 h ℚ)) : Set (w810138.v460876 h ℚ)) (w857491 3 R X : ℝ) := by
    have := ((w020316 (w857491 2 R X) (by positivity)).2.2 _ _ (mono _ _ _ (by positivity) (w796795 2 X) sh) w720962).2.1
    exact mono _ _ _ (by positivity)
      ((w899077 2 c2 _ w009678).trans (up 2 2 3 _ X (by norm_num) (by norm_num) le_rfl)) this
  have w236653 : w230523.v721114 ((w476996 𝔥 τ : Submodule ℚ (w810138.v460876 h ℚ)) : Set (w810138.v460876 h ℚ)) (w857491 6 R X : ℝ) := by
    have := rel h R (w857491 3 R X) τ (w481399 𝔥) hR h4 hs (fun z hz => ⟨hA.1.2.1 z (Submodule.mem_inf.1 hz).1,
      v473848 (𝔥 : Set (w810138.v460876 h ℚ)) z (Submodule.mem_inf.1 hz).2 _ hA.1.2.2⟩) w363367
    exact mono _ _ _ (by positivity) (up 5 3 6 _ X (by norm_num) (by norm_num) le_rfl) this
  have w108411 : w230523.v721114 ((pp (w476996 𝔥 τ) : Submodule ℚ (w810138.v460876 h ℚ)) : Set (w810138.v460876 h ℚ)) (w857491 7 R X : ℝ) := by
    have := (w617143 (w476996 𝔥 τ) (w857491 6 R X) (by positivity) w236653).1
    exact mono _ _ _ (by positivity)
      ((w899077 1 c1 _ hc1).trans (up 1 6 7 _ X (by norm_num) (by norm_num) le_rfl)) this
  have := ((w020316 (w857491 7 R X) (by positivity)).2.2 _ _ (mono _ _ _ (by positivity) (w796795 7 X) sh) w108411).2.1
  rw [w626091 hA]
  exact mono _ _ _ (by positivity)
    ((w899077 2 c2 _ w009678).trans (up 2 7 9 _ X (by norm_num) (by norm_num) le_rfl)) this

end w872523.P
