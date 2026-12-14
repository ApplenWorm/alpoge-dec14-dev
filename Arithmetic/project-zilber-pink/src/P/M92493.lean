import P.M69963
import P.M64142

set_option autoImplicit false
noncomputable section
namespace w399838.w881619.w345090
open w581521 w581521.v568754 Set Pointwise w399838.B.w529675
attribute [local instance] w845128

theorem w441847 (lv : w581521.F.w249175) (w357546 : w846000) (fr : w640954) (w131407 : B.w645653) (w962180 : B.w564513) : w089537 :=
    fun D M s r θ ζ b₀ b C C' κ M0 w654583 w097175 ge hb w269957 fs hC Γ w899098 V w321856 r' Θ δ d e K e0 fg _ co w292559 => by
  classical
  have g1 : Γ ≤ D.w499190 1 := fun γ g => w648609 lv (w899098.1 γ g)
  obtain ⟨Λ, l1, w079641, w166225, w285968⟩ := w938532 (Λ := D.w499190 M) g1 (fun _ u => w648609 lv (v905798 lv u)) (w225675 lv)
  obtain ⟨T, t1, t2⟩ := w899098.2
  obtain ⟨-, T', w368369, w740169⟩ := w399838.F.index (D := D) lv M0
  obtain ⟨N, U, n1, w570428, w074350, w809400, w888237⟩ := v537254 (H := D.w499190 1) (fun γ g => t2 γ (v905798 lv g)) fun γ g => w740169 γ (v905798 lv g)
  have i : v185394 D.L D.y₀ N b := ⟨fun γ g => w899098.1 γ (n1 g), U, w809400.trans ((Nat.factorial_le (Nat.mul_le_mul t1 w368369)).trans (by omega)),
    fun γ g => w888237 γ (w648609 lv g)⟩
  obtain ⟨P, -, p⟩ := w020806 lv w357546 w131407 w962180 i w899098 n1 w074350
  obtain ⟨Q, w087246, q⟩ := w020806 lv w357546 w131407 w962180 i (R := s) ⟨fun γ g => v905798 lv (w166225 g), T, t1, fun γ g => (t2 γ g).imp fun _ u => ⟨u.1, l1 u.2⟩⟩
    (n1.trans l1) w074350
  obtain ⟨ι, _, o, w802905, -, w538570, w179563, w413218⟩ := w550552 (Λ := D.w499190 M) fun γ g => t2 γ (v905798 lv g)
  obtain ⟨k, w456038, w475049⟩ := co.form
  obtain ⟨k₀, -, -, w303567, -⟩ := w097175.form
  have kf : ∀ i, v468098 D.L D.y₀ N (s * δ) (o i • V) := fun i =>
    (q.w488808 (q.c.km (Nat.mul_le_mul_right δ w456038) (w067909 (fun i => w079639 (le_inf n1 w570428) (w475049 i)) w292559))).1 _ (w079641 (w538570 i))
  have w554971 := p.inv w321856
  have w615437 : ∀ m, w557745 Λ (w219245 (o · • V) m) ⊆ w219245 (o · • V) m := by
    rintro m _ ⟨μ, u, x, h, rfl⟩
    refine w683646 (fun i i' => (o i')⁻¹ * (μ * o i) ∈ Γ) (fun i w => ?_) (fun i₁ i₂ i' a c => w413218 _ _ ?_) h
    · obtain ⟨β, a, γ, c, z⟩ := w285968 _ (mul_mem u (w079641 (w538570 i)))
      obtain ⟨i', v⟩ := w179563 β a
      have v' : (o i')⁻¹ * (μ * o i) ∈ Γ := by rw [z, ← mul_assoc]; exact mul_mem v c
      exact ⟨i', v', by rw [← v042732 w554971 v', mul_smul]; exact smul_mem_smul_set w⟩
    · simpa [mul_assoc] using mul_mem (inv_mem a) c
  have w312980 := fun m (h : m ∈ Finset.Icc 1 s) =>
    have w450018 : v468098 D.L D.y₀ Λ (b ^ 3 * δ) (w219245 (o · • V) m) := (w615437 m).antisymm w919389 ▸ q.c'.km (by
      rw [Finset.card_powersetCard, pow_succ b 2, mul_assoc, ← mul_assoc _ s]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ ((Nat.choose_le_two_pow _ _).trans
        (Nat.pow_le_pow_right two_pos (w802905.trans t1)))).trans (by omega)))) (q.w488808 (w625835 fr (Finset.univ.powersetCard m) fun B u =>
          q.w044747 kf ((Finset.mem_Icc.1 h).1.trans_eq (Finset.mem_powersetCard.1 u).2.symm))).2
    fs Λ w079641 w166225 _ _ d e K e0 fg w450018 fun σ f x h => by
      have w295574 : x ∈ D.X := w450018.elim fun _ z => (z.2.le h).1
      have m := fun i => w893910 lv (inv_mem (w538570 i)) w295574
      obtain ⟨x', x1, w838305, -⟩ := co.rat σ f x w295574
      refine ⟨x', w683646 (fun i i' => (σ ∘ ·) '' v439092 D.L D.y₀ Θ {v089970 (o i)⁻¹ x} = v439092 D.L D.y₀ Θ {v089970 (o i')⁻¹ x'}) (fun i w => ?_)
        (fun i₁ i₂ i' a c => ?_) h, w838305⟩
      · obtain ⟨y', w223984, y2, w501625⟩ := co.rat σ f _ (m i)
        obtain ⟨β, a, rfl⟩ := w097175.sep y' w223984 x' x1 (y2.symm.trans ((congrArg _ (w253126 lv w303567 le_rfl (inv_mem (w538570 i)) x)).trans w838305))
        obtain ⟨i', c⟩ := w179563 β a
        refine ⟨i', w501625.trans ?_, ?_⟩
        · rw [← w963817]
          exact (w253126 lv w475049 inf_le_right (Subgroup.mem_inf.2 ⟨c, mul_mem (inv_mem (w538570 i')) a⟩) y').symm
        · rw [← v042732 w554971 c]
          exact smul_mem_smul_set (w812870 w292559 f (mem_smul_set_iff_inv_smul_mem.1 w) w223984 w501625)
      obtain ⟨ε, a1, a2⟩ := co.sep _ (m i₁) _ (m i₂) (image_injective.2 σ.injective.comp_left (a.trans c.symm))
      rw [Subgroup.mem_inf] at a1
      have : o i₂ * (ε * (o i₁)⁻¹) = 1 := congrArg Subtype.val (w964983.P.v456095 lv w654583 w295574 ⟨_, mul_mem (w538570 i₂) (mul_mem a1.2 (inv_mem (w538570 i₁)))⟩ (by
        rw [w963817, w963817, ← a2]; exact smul_inv_smul (o i₂) x))
      exact (w413218 _ _ (by rw [inv_eq_of_mul_eq_one_right this, inv_mul_cancel_right]; exact a1.1)).symm
  obtain ⟨i₀, z⟩ := w179563 1 (one_mem _)
  have a := fun W (w : W ∈ {W | w061664 D.L D.y₀ Γ V W}) => (p.lift w321856 w).imp fun y u => And.intro u.1.1 (And.intro u.2
    ((q.opt (y := y) kf i₀ (((one_smul _ V).symm.trans (v042732 w554971 z)) ▸ u.1) w615437).imp fun m v =>
      And.intro (Finset.mem_Icc.2 ⟨v.1, v.2.1.trans (w802905.trans t1)⟩) v.2.2))
  have w747348 : 1 ≤ b := by have := Nat.factorial_pos (s * M ^ D.n ^ 2); omega
  have w583709 : s ≤ b := (Nat.le_mul_of_pos_left s (Nat.two_pow_pos s)).trans (by omega)
  have c1 : ∀ e, (b : ℝ) ^ 2 * C (b ^ 3 * δ) e ≤ C' δ e := fun e => by exact_mod_cast hC δ e
  have c2 : (1 : ℝ) ≤ b := by exact_mod_cast w747348
  have w915672 : 0 ≤ C (b ^ 3 * δ) e * (d : ℝ) ^ (1 / (e : ℝ)) := by positivity
  have w905775 := (mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right (c1 e) (Real.rpow_nonneg d.cast_nonneg (1 / (e : ℝ))))
  obtain ⟨f1, f2⟩ := q.w361913 a fun m h => ⟨(w312980 m h).1, Nat.le_floor (w312980 m h).2.1⟩
  refine ⟨f1, le_trans ?_ w905775, fun W w => ?_⟩
  · refine (Nat.cast_le.2 (f2.trans (Nat.mul_le_mul w583709 (Nat.mul_le_mul_right _ w087246)))).trans ?_
    rw [← mul_assoc, ← pow_two, Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le w915672) (by positivity)
  obtain ⟨y, u, rfl, m, h, w'⟩ := a W w
  obtain ⟨⟨_, ⟨𝒢, w617143, rfl⟩, w020316⟩, _, s1, A, a1, a2, rfl⟩ := (w312980 m h).2.2 _ w'
  obtain ⟨-, -, w833695, -, le⟩ := w131407 D N (w365333 i)
  obtain ⟨S₀, s0⟩ := le y u
  obtain ⟨_, _, -, x, ne, -⟩ := u.2.1.mono (w919389.trans s1.1.2)
  obtain ⟨t, w823203, rfl⟩ := q.v159054 (w833695 _ s0.1.1) (w833695 _ ⟨_, a2, ⟨x, ne⟩, rfl⟩) (((q.v540313 u s0).unique s1).trans (w573963 (n1.trans l1) _).symm)
  obtain ⟨t', u1, w780697, w991243⟩ := w253389 lv ge w899098 (w166225 (q.t t w823203))
  refine ⟨⟨_, ⟨𝒢, fun P m => ⟨(w617143 P m).1.trans ((le_mul_of_one_le_left w915672 (one_le_pow₀ c2)).trans w905775), (w617143 P m).2⟩, rfl⟩,
    q.comp p u l1 (fun Y c g => ?_) w020316⟩, _, p.v540313 u s0, ?_⟩
  · rintro _ ⟨μ, v₀, x, j, rfl⟩
    obtain ⟨β, v, γ, v', rfl⟩ := w285968 μ v₀
    have := g (p.inv c ⟨γ, v', x, j, rfl⟩)
    rw [mul_smul]
    exact ⟨w893910 lv v this.1, fun P m x w => this.2 P m x ((w253126 lv w303567 le_rfl v _).le w)⟩
  refine Eq.subst (motive := w571007 D.L D.y₀ Γ _) ((w207126 w991243).symm.trans ((congrArg (w557745 Γ) (smul_smul (t * t'⁻¹) t' _)).trans ?_))
    (w992969 lv u1 w780697 a1 a2 ?_)
  · rw [inv_mul_cancel_right]
    exact ((congrArg (w059429 Γ) (w992061 w074350 (w166225 (q.t t w823203)) _)).trans (w573963 n1 _)).symm
  have n : D.n * (D.n * b₀ + 1) ^ s ≤ (b ^ 2) ^ κ := by
    refine le_trans ?_ ((Nat.le_self_pow two_ne_zero b).trans (Nat.le_self_pow w269957.ne' _))
    exact (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) s)).trans ((pow_succ' (D.n * b₀ + D.n + 1) s).ge.trans (by omega))
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (show _ ≤ ((b : ℝ) ^ 2) ^ κ by exact_mod_cast n) (by positivity)).trans ?_
  rw [← mul_pow, ← mul_assoc]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (c1 1) d.cast_nonneg) κ
end w399838.w881619.w345090
