import P.M04983

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace w399838.U
open w581521 w581521.v568754 Matrix Set w399838.U.w313887 w399838.K

theorem w928790 (lv : F.w249175) (D : w063846) {i : ℕ} (l : 3 ^ (D.n * D.n) ≤ i) : v185394 D.L D.y₀ (w499190 D.L D.y₀ 3) i := by
  classical
  refine ⟨fun γ g => v905798 lv (M := 3) g, Finset.univ.image fun m : Fin D.n × Fin D.n → ZMod 3 => Classical.epsilon fun t : w473129 D.n =>
    w323984 D.L D.y₀ t ∧ (fun p : Fin D.n × Fin D.n => (t.1 p.1 p.2 : ZMod 3)) = m, Finset.card_image_le.trans (by simpa using l),
    fun γ g => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ fun p => (γ.1 p.1 p.2 : ZMod 3)), ?_⟩⟩
  suffices k : ∀ t : w473129 D.n, (w323984 D.L D.y₀ t ∧ (fun p : Fin D.n × Fin D.n => (t.1 p.1 p.2 : ZMod 3)) =
      fun p => (γ.1 p.1 p.2 : ZMod 3)) → t⁻¹ * γ ∈ D.w499190 3 from k _ (Classical.epsilon_spec (p := fun t : w473129 D.n => w323984 D.L D.y₀ t ∧
        (fun p : Fin D.n × Fin D.n => (t.1 p.1 p.2 : ZMod 3)) = fun p => (γ.1 p.1 p.2 : ZMod 3)) ⟨γ, g, rfl⟩)
  rintro t ⟨a, b⟩
  refine ((lv D 3).1 _).2 ⟨v905798 lv (mul_mem (inv_mem (w648609 lv a)) (w648609 lv g)), fun i j => ?_⟩
  rw [Units.val_mul, ← t.inv_mul, ← Matrix.mul_sub, Matrix.mul_apply]
  exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 3).1 (congrFun b (k, j))) _
theorem w594366 {n : ℕ} {L : w148367 n} {J Γ} {c c' : ℕ → ℕ} (h : w931419 L J Γ c) (l : ∀ δ, c δ ≤ c' δ) : w931419 L J Γ c' :=
  fun V v => ⟨(h V v).1, fun δ u => let ⟨a, b, d⟩ := (h V v).2 δ u; ⟨a, b.trans (l δ), fun W w => (d W w).imp fun _ z =>
    ⟨z.1.imp fun _ t => ⟨fun f i => (t.1 f i).imp fun _ k => ⟨k.1.trans (l δ), k.2⟩, t.2⟩, z.2⟩⟩⟩
theorem w129036 {b t x : ℕ} (h : b ≤ t) (l : x ≤ ack 21 t) : A 1 (x + b) ≤ ack 21 (t + 2) := by
  have := lt_ack_right 21 t
  refine (ack_le_ack (show 6 ≤ 20 by omega) (le_trans ?_ ((ack_mono_left _ (show 2 ≤ 20 by omega)).trans_eq
    (ack_succ_succ 20 t).symm))).trans_eq (ack_succ_succ 20 (t + 1)).symm
  simp only [ack_two]
  change _ ≤ 2 * ack 21 t + 3
  omega
theorem w433148 {F : ℕ → ℕ} (g : w265480 F) (h : ∀ R, w524132 R → F R ≤ ack 18 R) {a y : ℕ} (b : w524132 a) (l : a + 99 ≤ y) (m : ℕ) :
    (fun d => w733626 F (d + a))^[m] y ≤ ack 21 (y + m) := by
  induction m with
  | zero => exact (lt_ack_right _ _).le
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have := lt_ack_right 21 (y + m)
    obtain ⟨z, e⟩ : ∃ z, ack 21 (y + m) = z + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
    have b' : w524132 (z + 1 + a) := b.trans le_add_self
    have k : ∀ j, (w601798 g b').v836415 j ≤ ack 19 (z + 1 + a + j) := fun j => j.rec (lt_ack_right _ _).le fun j i =>
      ((w601798 g b').v639272 j).trans_le ((h _ ((w601798 g b').w774495 j)).trans ((ack_mono_right 18 i).trans_eq (ack_succ_succ 18 _).symm))
    refine (g.mono.iterate 99 (Nat.add_le_add_right (ih.trans_eq e) a)).trans ((k 99).trans (((ack_mono_right 19 (le_trans ?_
      (ack_mono_left z (show 2 ≤ 20 by omega)))).trans_eq (ack_succ_succ 19 z).symm).trans_eq
        ((congrArg (ack 20) e.symm).trans (ack_succ_succ 20 _).symm)))
    simp only [ack_two]
    omega

theorem w812365 (fx : w299695.w409063) (lv : F.w249175) (sp : w701412) (w001567 : w660895) (w296653 : w879633) : U.w408297 := fun w794211 w730706 w166225 w899098 mv F ok w222759 n L J Γ s m w942729 i => by
  have g := ok.w779923.1.tow265480
  have b : w524132 (s + 65536) := le_add_self
  have o : ∀ i, s ≤ (w601798 g b).v836415 i := fun i => le_self_add.trans ((w601798 g b).up (Nat.zero_le i))
  have w710186 : ∀ i, v721114 L ((w601798 g b).v836415 i) := fun i => ⟨w942729.1.trans (o i), fun a j k => (w942729.2 a j k).trans (Int.ofNat_le.2 (o i))⟩
  obtain ⟨J', w630743, w367541⟩ := ok.w253539 n L _ b (w710186 0) J m
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : w063846, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ w630743⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : w224615 D ((w601798 g b).v836415 1) := ⟨(w601798 g b).w774495 1, w710186 1, w367541⟩
  have l : v080436 3 ((w601798 g b).v836415 1) := ⟨three_pos, dvd_rfl, le_trans (by decide) sd.1⟩
  obtain ⟨S, N, w597550⟩ := w801752 ok.w457948
  have up : ∀ j, F ((w601798 g b).v836415 1) ≤ (w601798 g b).v836415 (2 + j) := fun j => ((w601798 g b).v639272 1).ge.trans (w601798 g b).up
  have u0 := fun j => (ok.w779923.1.w085608 _).trans (up j)
  obtain ⟨n1, w570428, w074350, w809400, w888237⟩ := N.nm D 3 _ sd l
  have : w219439 (w601798 g b) ((S.C D).r 3) 2 := ⟨n1.trans (u0 0)⟩
  have : w219439 (w601798 g b) D.n 0 := ⟨(w710186 0).1⟩
  have : w219439 (w601798 g b) (A 27 ((w601798 g b).v836415 2)) 5 := ⟨w411932 g b 2 3 le_rfl⟩
  have w097175 := ((S.C D).base 3 three_pos dvd_rfl).1.model
  obtain ⟨α, a1, a2, a3⟩ := G.w710101 (D := D) (E := D) (fun i => i) (fun _ _ => rfl) (fun _ u => u) sd.1
  have gp := N.w779923 D D α 0 3 3 _ sd sd l l a1 (fun _ => w037932 sd.1 (mul_zero (0 : ℝ))) a2
  simp only [a3] at gp
  have dg := w056784.A.w992178.mono ((w056784.A.w956071 fx w097175 (δ := (w601798 g b).v836415 6) (w228561 ((w601798 g b).w774495 2) (o097893 _ _ _) (o097893 _ _ _) w001567 w296653
    (w399838.K.P.w377051 gp (u0 0)) w097175) (o097893 _ _ _) (o097893 _ _ _) (V := D.X) ⟨∅, nofun, by simp⟩).2 _
      ⟨⟨((sp S D).sub _ (sp S D).top).1, subset_rfl⟩, fun _ u _ => u.2⟩) (ω' := (w601798 g b).v836415 15) (by rw [w056784.A.w219224]; exact o097893 _ _ _)
  have f1 : Monotone fun d => w733626 F (d + (w601798 g b).v836415 1) := fun _ _ h => g.mono.iterate 99 (Nat.add_le_add_right h _)
  have f2 : Monotone fun δ => (fun d => w733626 F (d + (w601798 g b).v836415 1))^[3 * (w601798 g b).v836415 15 + 9] (δ + (w601798 g b).v836415 15) :=
    fun _ _ h => f1.iterate _ (Nat.add_le_add_right h _)
  obtain ⟨a, x1, r, θ, ζ, -, w838305, w862646⟩ := w222759 D _ 3 _ sd (w597550 D) l
  obtain ⟨w223984, T, y2, w501625⟩ := ((mv _ _ J m _ w630743).1 Γ s id).1 i
  refine ((mv _ _ J m _ w630743).1 Γ s _).2 (w594366 (w899098 _ _ _ D.mem _ Γ _ _ ((w601798 g b).w774495 15) (w928790 lv D (o097893 _ _ _)) ⟨w223984, T, y2.trans (o 15), w501625⟩
    (fun _ _ h => ack_mono_right 6 (Nat.add_le_add_right (f2 h) _)) (w166225 D _ _ _ r θ ζ a ((w601798 g b).w774495 15)
      ⟨n1.trans (u0 13), w570428.imp fun _ k => ⟨k.1.trans (u0 13), k.2⟩, w074350, w802943 w809400 (u0 13), w888237⟩ (x1.trans (up 13)) f2 (G.w370755 w838305 (up 13)) w862646
      (w730706 D _ _ _ ((w601798 g b).w774495 15) (o097893 _ _ _) dg f1 (fun x => (w349825 g (by omega) x).trans (g.mono.iterate 99 le_self_add))
        (w794211 F ok D _ _ sd (w597550 D))))) fun δ => ?_)
  have b' : w524132 (δ + s + 65536) := le_add_self
  have : w219439 (w601798 g b') ((w601798 g b).v836415 15) 15 := ⟨g.mono.iterate 15 (Nat.add_le_add_right le_add_self _)⟩
  have : w219439 (w601798 g b') δ 0 := ⟨le_self_add.trans le_self_add⟩
  have : w219439 (w601798 g b') (A 1 (δ + (w601798 g b).v836415 15)) 17 := ⟨w411932 g b' 16 1 (o097893 _ _ _)⟩
  refine (w129036 (by omega) (w129036 (by omega) (w433148 g ok.w779923.2 ((w601798 g b).w774495 1) ((o097893 (w601798 g b) _ 15).trans le_add_self) _))).trans
    ((ack_mono_right 21 (((o097893 (w601798 g b') _ 99).trans (G.w963564 g ok.w779923.2 _ b')).trans ?_)).trans_eq (ack_succ_succ 21 _).symm)
  exact ((ack_mono_right 20 (le_trans (by omega) (add_add_one_le_ack 21 (δ + s)))).trans_eq (ack_succ_succ 20 _).symm).trans
    (ack_succ_right_le_ack_succ_left 21 _)

end w399838.U
