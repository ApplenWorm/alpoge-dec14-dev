import P.M72773

set_option autoImplicit false
noncomputable section
namespace w581521.w704916.P
open Matrix Finset Complex Filter Topology w581521.L
open w240050 (w151962)
open v783488.w851393 (w959996)
variable {D : w063846} {K : w151962 D} {μ : w018474 K} {n : ℕ} (c : v405338 μ n) {y : w295602 D.n ℝ} {ι : Type}

theorem w292499 (D : w063846) : ∃ e : w427199 D.n ℂ, ∀ x, (w176945 D x ↔ e *ᵥ x = 0) ∧ e * ad D.L ℂ x = ad D.L ℂ (e *ᵥ x) ∧
    ad D.L ℂ x * e = ad D.L ℂ (e *ᵥ x) := by
  obtain ⟨e, w140793⟩ := w240050.w620167.ex D
  refine ⟨_, fun x => ⟨⟨fun h => w240050.w620167.w001567 w140793 w964983.P.w350410 (neg_ne_zero.2 I_ne_zero) w240050.w620167.w476498
    (fun w m => m.self_of_nhdsWithin w964983.P.w350410) x (eventually_mem_nhdsWithin.mono fun z m => by
      simp [show ad D.L ℂ (v337716 z) *ᵥ x = 0 from h z m]), fun h y hy => ?_⟩, (w240050.w620167.w720830 D e w140793).2.1 x⟩⟩
  rw [w063846.w046811, ← w240050.w620167.w082389 w140793 hy, ← ((w240050.w620167.w720830 D e w140793).2.1 _).2, ← mulVec_mulVec, h, mulVec_zero]
theorem w442894 [Fintype ι] (a : ι → μ.M) {u u' : μ.M} (h : ∀ y, c.w799124 y → (∀ i, a i ∈ μ.O y) → ∃ z, w820043 μ y u z ∧ w820043 μ y u' z) :
    u = u' := by
  obtain ⟨y, m, p⟩ := w455979 (Sum.elim a (Sum.elim c.t fun q : Fin n × Fin K.N => c.δ q.1 (μ.v q.2)))
  exact w644857 m (((w309294 (c := c) ⟨m, fun b => ⟨p (.inr (.inl b)), fun z o => c.sp b z ▸ sum_mem fun q _ =>
    mul_mem (p (.inr (.inr (b, q)))) (w320728 m o _)⟩⟩).and (w926634 m fun i => p (.inl i))).mono fun x q => h x q.1 q.2)
variable {c} in
theorem w509503 (w636601 : w078078) (r : c.w799124 y) {x : w295602 D.n ℂ} (h : w176945 D x) (w : List (Fin n)) (b : Fin n) :
    (μ.val y ∘ c.row w b) ⬝ᵥ x = 0 := (w409315 r w b _).2.symm.trans
  ((congrArg _ ((w737934 c _ _ _).symm.trans ((w636601 D K μ n c).1 _ h _ _))).trans (w820043.v665726 r.1).2)
theorem w445168.ad (hy : y ∈ D.X) {ζ : w295602 D.n μ.M} {z} (h : ∀ i, w820043 μ y (ζ i) (z i)) : w445168 μ y (ad D.L μ.M ζ) (ad D.L ℂ z) :=
  w445168.v654344 hy (fun _ _ _ => w820043.int hy _) h
theorem w338678 (hy : y ∈ D.X) {p : w295602 D.n ℂ} (e : D.w046811 y *ᵥ p = I • p) (z : w295602 D.n ℂ) :
    D.pm y *ᵥ (ad D.L ℂ (-I • v337716 y + p) *ᵥ z + z) = 0 := by
  have a : D.pm y *ᵥ ad D.L ℂ p *ᵥ z = 0 := eq_zero_of_mulVec_eq_zero (w084195 D.mem)
    (funext fun j => (single_one_dotProduct j _).symm.trans ((toBilin'_apply' _ _ _).symm.trans (by
      change v783488.w505966.v027078 D _ _ = 0
      rw [v783488.w505966.w201046, v783488.w505966.w494863, mulVec_mulVec, w964983.P.w085426 hy e, zero_mulVec]
      simp)))
  rw [w512220, add_mulVec, add_right_comm, mulVec_add, a, add_zero, w758509, smul_mulVec, v783488.w851393.w243478]
  simp only [w063846.w046811, mulVec_add, mulVec_smul, v783488.w851393.w778835 (w959996 hy)]
  match_scalars <;> ring_nf <;> simp

theorem w956829 (w109143 : N.w781405) (w636601 : w078078) {ζ : w295602 D.n μ.M} (h0 : ∀ b, c.row [] b ⬝ᵥ ζ = 0)
    (h1 : ∀ i b, c.row [i] b ⬝ᵥ ζ = if i = b then -1 else 0) :
    (∀ u e, c.row u e ᵥ* ad D.L μ.M ζ ^ 3 = c.row u e ᵥ* ad D.L μ.M ζ) ∧ (∀ e, c.row [] e ᵥ* ad D.L μ.M ζ = -c.row [] e) ∧
      ∀ v, (∀ u e, u.length ≤ 1 → c.row u e ⬝ᵥ v = 0) → ∀ u e, c.row u e ⬝ᵥ ad D.L μ.M ζ *ᵥ v = c.row u e ⬝ᵥ v := by
  obtain ⟨ε, hε⟩ := w292499 D
  have w723876 := fun y (r : c.w799124 y) u e k => (⟨w616247 r u e k, rfl⟩ : w820043 μ y _ ((μ.val y ∘ c.row u e) k))
  have pt : ∀ y, c.w799124 y → (∀ i, ζ i ∈ μ.O y) → w445168 μ y (ad D.L μ.M ζ) (ad D.L ℂ (μ.val y ∘ ζ)) ∧ ∃ p, D.w046811 y *ᵥ p = I • p ∧
      ad D.L ℂ (-I • v337716 y + p) ^ 3 = ad D.L ℂ (-I • v337716 y + p) ∧ ε * ad D.L ℂ (μ.val y ∘ ζ) = ε * ad D.L ℂ (-I • v337716 y + p) :=
    fun y r o => by
      have d := fun u e => (w820043.v580090 r.1 (w723876 y r u e) fun i => ⟨o i, rfl⟩).2.symm
      obtain ⟨p, p1, -, w042049, w182631, w682313⟩ := w167635 w109143 w636601 r (fun b => (d _ b).trans (h0 b ▸ (w820043.v665726 r.1).2)) fun i b => (d _ b).trans (by
        rw [h1]; split_ifs; exacts [((w820043.v122109 r.1).v480196 r.1).2, (w820043.v665726 r.1).2])
      refine ⟨w445168.ad r.1 fun i => ⟨o i, rfl⟩, p, p1, ((isUnit_iff_isUnit_det _).2 w042049.1).mul_right_cancel ?_, ?_⟩
      · rw [← w182631, ← (SemiconjBy.pow_right (w042049.2 _) 3).eq, ← w042049.2, w758509, _root_.smul_pow, w178239 (w959996 r.1), smul_neg, ← neg_smul]
        congr 2
        rw [pow_three, v783488.w851393.w096610]; ring
      · rw [(hε _).1, mulVec_sub, sub_eq_zero] at w682313
        rw [(hε _).2.1, (hε _).2.1]; exact congrArg _ w682313
  have kl : ∀ y, c.w799124 y → ∀ u e x x', ε *ᵥ x = ε *ᵥ x' → (μ.val y ∘ c.row u e) ⬝ᵥ x = (μ.val y ∘ c.row u e) ⬝ᵥ x' :=
    fun y r u e x x' h => sub_eq_zero.1 ((dotProduct_sub _ _ _).symm.trans (w509503 w636601 r ((hε _).1.2 (by
      rw [mulVec_sub, h, sub_self])) u e))
  have cm := fun x => (hε x).2.1.trans (hε x).2.2.symm
  refine ⟨fun u e => funext fun j => w442894 c ζ fun y r o => ?_, fun e => funext fun j => w442894 c ζ fun y r o => ?_,
    fun v h u e => w442894 c (Sum.elim ζ v) fun y r o => ?_⟩
  · obtain ⟨a, p, -, p2, w042049⟩ := pt y r o
    refine ⟨_, pow_three (ad D.L μ.M ζ) ▸ w820043.v580090 r.1 (w723876 y r u e) fun k => a.mul r.1 (a.mul r.1 a) k j,
      (congrArg (w820043 μ y _) (kl y r u e _ _ (funext fun k => congrFun (congrFun (?_ : ε * _ = ε * _) k) j))).mp
        (w820043.v580090 r.1 (w723876 y r u e) fun k => a k j)⟩
    rw [← mul_assoc, w042049, cm, mul_assoc, ← mul_assoc ε, w042049, cm, mul_assoc, w042049, cm, ← mul_assoc, ← mul_assoc, ← pow_three', p2]
  · obtain ⟨a, p, p1, -, w042049⟩ := pt y r o
    refine ⟨_, w820043.v580090 r.1 (w723876 y r [] e) fun k => a k j, (congrArg (w820043 μ y _) ?_).mp (w820043.v480196 r.1 (w723876 y r [] e j))⟩
    have := (((w636601 D K μ n c).2 y r).1 _).1.2 (w338678 r.1 p1 (Pi.single j 1)) [] e le_rfl
    rw [dotProduct_add, dotProduct_single_one, mulVec_single_one] at this
    exact (eq_neg_of_add_eq_zero_left this).symm.trans (kl y r [] e _ _ (funext fun k => congrFun (congrFun w042049.symm k) j))
  · obtain ⟨a, p, p1, -, w042049⟩ := pt y r fun i => o (.inl i)
    have w628036 := fun i => (⟨o (.inr i), rfl⟩ : w820043 μ y (v i) ((μ.val y ∘ v) i))
    refine ⟨_, w820043.v580090 r.1 (w723876 y r u e) fun k => w820043.v580090 r.1 (a k) w628036, (congrArg (w820043 μ y _) (kl y r u e _ _ ?_)).mp
      (w820043.v580090 r.1 (w723876 y r u e) w628036)⟩
    have := (hε _).1.1 ((((w636601 D K μ n c).2 y r).1 (μ.val y ∘ v)).2.1.1 fun u e l =>
      (w820043.v580090 r.1 (w723876 y r u e) w628036).2.symm.trans (h u e l ▸ (w820043.v665726 r.1).2))
    rw [mulVec_sub, sub_eq_zero] at this
    change _ = ε *ᵥ ad D.L ℂ _ *ᵥ _
    rw [mulVec_mulVec, w042049, cm, ← mulVec_mulVec, this, mulVec_mulVec _ (ad _ _ _) ε, ← cm, ← mulVec_mulVec, w512220, add_mulVec,
      mulVec_mulVec _ (ad _ _ p), w964983.P.w085426 r.1 p1, zero_mulVec, add_zero, w758509, smul_mulVec,
      show ad D.L ℂ (v337716 y) *ᵥ _ = _ from v783488.w851393.w366738 (w959996 r.1) _, smul_smul]
    simp

end w581521.w704916.P
