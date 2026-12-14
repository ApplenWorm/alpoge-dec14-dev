import P.M18356
import P.M11447
import P.M49642
import P.M22192
set_option autoImplicit false

noncomputable section
namespace w228282.w954241
open Matrix Complex w810138 w810138.w994896 w810138.w047994 w228282.w642562
open w810138.w527224 (v574918 v657442 v458770 v229546 w977481 w259060)
variable {g r M : ℕ}

theorem w924391 {T : w300491 (g + r)} (h : T.IsSymm) (a : v574918 (g + r)) (N : ℚ) :
    (v956908 T fun i => (a i : ℚ) / N) = w782478 T ((N : ℂ)⁻¹ • w684624 a) := by
  rw [show (N : ℂ)⁻¹ • w684624 a = fun i => (((a i : ℚ) / N : ℚ) : ℂ) from funext fun i => by simp [w252276, div_eq_inv_mul], v956908,
    w774171 h _ (fun n j => Fin.addCases (fun i => (n i : ℂ)) (fun _ => 0) j + -(((a (.inr j) : ℚ) / N : ℚ) : ℂ))
      (fun n => funext fun i => (congrArg (· + _) (Fin.addCases_left i)).trans (sub_eq_add_neg _ _).symm)
      fun n => funext fun i => (congrArg (· + _) (Fin.addCases_right i)).trans (zero_add _)]
  refine tsum_congr fun n => congrArg ex ((sub_eq_add_neg _ _).trans (congrArg (HAdd.hAdd _) ?_))
  rw [← neg_div, ← neg_dotProduct]
  exact congrArg₂ (fun x y : Fin (g + r) → ℂ => x ⬝ᵥ y / 2) (funext fun j => neg_neg _) rfl
theorem w365978 (i : w613553 g) : w694113 g r (.inl i) = Sum.map (Fin.castAdd r) (Fin.castAdd r) i := by cases i <;> rfl
theorem w728615 (η : v574918 g) (x : w613553 g ⊕ (Fin r ⊕ Fin r)) : v504839 η (w694113 g r x) = Sum.elim η 0 x :=
  congrArg (Sum.elim η 0) ((w694113 g r).symm_apply_apply x)
theorem w077867 (η : v574918 g) : w462872 (v504839 (r := r) η) = η := funext fun i => (congrArg (v504839 η) (w365978 i).symm).trans (w728615 η _)
theorem w228894 (η : v574918 g) : v665522 (v504839 (r := r) η) = 0 := funext fun j => w728615 η (.inr (.inr j))
theorem w968397 (η : v574918 g) : v641011 (v504839 (r := r) η) = 0 := funext fun j => w728615 η (.inr (.inl j))
theorem w443594 {κ : Type} {a : κ → ℤ} (h : a = 0) : w684624 a = 0 := by rw [h, map_zero]
theorem w174187 {T : w300491 (g + r)} (h : T.IsSymm) {a : v574918 (g + r)} (e : v665522 a = 0) (N : ℚ) :
    (v956908 T fun i => (a i : ℚ) / N) = w456816 (v918804 T) fun i => ((w462872 a i : ℤ) : ℚ) / N := (w924391 h a N).trans (w219278 T e N)

theorem w427287 : w055004 := by
  intro g r h h0 T hT
  have hc : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have u : ∀ a : v574918 (g + r), (v956908 T fun i => (a i : ℚ) / (2 * h)) = w782478 T (((2 * h : ℕ) : ℂ)⁻¹ • w684624 a) := fun a =>
    (w924391 hT.1 a _).trans (by push_cast; rfl)
  have h1 : ∀ m : v574918 g, w462872 (w684624 (v504839 (r := r) m)) = w684624 m := fun m => congrArg w684624 (w077867 m)
  have h2 : ∀ m : v574918 g, v665522 (w684624 (v504839 (r := r) m)) = 0 := fun m => w443594 (w228894 m)
  have h3 : ∀ m : v574918 g, v641011 (w684624 (v504839 (r := r) m)) = 0 := fun m => w443594 (w968397 m)
  refine ⟨?_, fun a => ?_, fun a n => ?_, fun a j => ?_, fun a b c d y e => ?_, fun a => ?_⟩
  · simp only [w174187 hT.1 (w228894 _), w077867]
    exact (w810138.w954241.w558434 g h h0 _ hT.2).1
  all_goals simp only [u, w755921 h0]
  · rw [map_neg, smul_neg, w949334]
  · rw [map_add, w959317, smul_add, smul_smul, show ((2 * h : ℕ) : ℂ)⁻¹ * ((2 * h : ℤ) : ℂ) = 1 by push_cast; field_simp,
      one_smul, w009028 T _ (h1 n) (h2 n), w163786, w810138.w954241.w060525, w977481]
    congr 2; push_cast; field_simp; ring
  · rw [low, w699523, w977481]
    congr 2; push_cast; field_simp; ring
  · simp only [map_add, smul_add]
    rw [w347859 hT.2 h1 h2 h3 (y := ((2 * h : ℕ) : ℂ)⁻¹ • w684624 y) (by
      simp only [← smul_add, ← map_add]; rw [add_assoc _ y, ← two_smul ℤ y, e, map_zero, smul_zero])]
    refine Finset.sum_congr rfl fun m _ => congrArg (· * _) ?_
    rw [w201544, w810138.w954241.w060525, w977481]; congr 1; push_cast; field_simp; ring
  · exact w142444 hT.2 h1 h2 h3 _

theorem w118672 {T : w300491 (g + r)} (h : T.IsSymm) {N : ℕ} (h0 : 0 < N) {a b : v574918 (g + r)}
    (d : ∀ i, ((2 * N ^ 2 : ℕ) : ℤ) ∣ a i - b i) (e : v665522 a = v665522 b) :
    (v956908 T fun i => (a i : ℚ) / N) = v956908 T fun i => (b i : ℚ) / N := by
  rw [w924391 h, w924391 h, Rat.cast_natCast, w019143 T h0 d e]
def w641847 (k : w247873 g r M) : v574918 (g + r) := Sum.elim (Fin.addCases (fun i => w175595 k.2 (.inl i)) fun _ => 0)
  (Fin.addCases (fun i => w175595 k.2 (.inr i)) fun j => k.1.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then -M else 0)
theorem w210605 (h : 0 < M) (T : w300491 (g + r)) (k : w247873 g r M) : w228282.co M T k = v956908 T fun i => (w641847 k i : ℚ) / M := by
  refine congrArg (v956908 T) (funext fun i => ?_)
  obtain ⟨o, c⟩ := k
  rcases i with i | i <;> induction i using Fin.addCases <;> simp only [w641847, Sum.elim_inl, Sum.elim_inr, Fin.addCases_left,
    Fin.addCases_right, w175595, Int.cast_natCast, Int.cast_zero, zero_div]
  cases o
  · simp
  · simp only [Option.elim]
    split_ifs <;> simp [h.ne']
theorem w845969 (k : w247873 g r M) : v641011 (w641847 k) = 0 := funext fun j => by simp [w641847]
theorem w612720 (c : w529675 g M) : v665522 (w641847 (r := r) (none, c)) = 0 := funext fun j => by simp [w641847]
theorem w473528 (L : ℕ) (c₀ : w529675 g M) (T : w300491 (g + r)) (a : v574918 (g + r)) :
    w204465 L c₀ T a = (v956908 T fun i => (a i : ℚ) / (4 * L : ℕ)) / w228282.co M T (none, c₀) := by rw [w204465, Nat.cast_mul, Nat.cast_ofNat]

theorem w632540 (M0 : 0 < M) (c₀ : w529675 g M) {u : ℕ → v460876 (g + r) ℤ} (hu : w217070 (2 * M) (w769232 (u (2 * M ^ 2))) 1) :
    ∃ k : ℕ, ∀ σ T T', w219914 σ T T' u → w228282.co M T (none, c₀) ≠ 0 → (w217070 (2 * M ^ 2) (u (2 * M ^ 2)) 1 → w642562.w882505 M ^ k = 1) ∧
      ∀ L N : ℕ, 0 < N → 32 * L ^ 2 ∣ N → ∀ a, σ (w204465 L c₀ T a) = w642562.w882505 M ^ k * w204465 L c₀ T' (u N *ᵥ a) := by
  obtain ⟨n, hn⟩ := w810138.w954241.w199050 hu (w462872 (w641847 (r := r) (none, c₀)))
  obtain ⟨k, hk⟩ := w292825.w557412 M0 (-v657442 n (w462872 (w641847 (r := r) (none, c₀))))
  refine ⟨k, fun σ T T' m n0 => ?_⟩
  obtain ⟨κ, w269957, hκ⟩ := m.val
  have e1 := hκ M _ (by positivity) dvd_rfl (w641847 (none, c₀))
  rw [← w210605 M0] at e1
  have e2 : w228282.co M T' (none, c₀) = w642562.w882505 M ^ k * v956908 T' fun i => ((u (2 * M ^ 2) *ᵥ w641847 (none, c₀)) i : ℚ) / M := by
    rw [w210605 M0, w174187 m.tgt.1 (w612720 _), w174187 m.tgt.1 ((w482830 (m.row _) _).trans (w612720 _)),
      (w542992 (w845969 _) (w612720 _)).trans hn, w810138.w954241.w579209 _ _ _ M0, w642562.w882505, hk, ← mul_assoc, ← w958366, Int.cast_neg, neg_div, neg_add_cancel, w287139, one_mul]
  have z0 : w642562.w882505 M ^ k ≠ 0 := pow_ne_zero _ (w714227 _)
  have n1 := right_ne_zero_of_mul (e1.symm.trans_ne ((map_ne_zero σ).2 n0))
  refine ⟨fun h => ?_, fun L N w314287 d a => ?_⟩
  · rw [w210605 M0, w118672 m.tgt.1 M0 (w292825.w151254 h _) (w482830 (m.row _) _).symm] at e2
    exact (mul_eq_right₀ n1).1 e2.symm
  · rw [w473528, w473528, map_div₀, hκ (4 * L) N w314287 (by convert d using 1; ring), e1, e2]
    field_simp

theorem w509621 (w841755 : w701186) (w731638 : w445206) : w360912 := by
  rintro g r M ⟨⟨q, hq⟩, lw, -⟩ c₀ γ hγ w905775
  obtain ⟨c, 𝒯, G, -⟩ := lw g (.inl rfl)
  have B := w841755 g r M c 𝒯 G
  have P := ((B.mem γ).1 hγ).1
  have c2 := w292825.w257109 ⟨32 * q, by omega⟩ w905775 ((B.w602365 γ hγ).1.imp_right And.right)
  have w915672 : w217070 32 (w769232 γ.1) 1 := w628060 ⟨4 * q, by omega⟩ c2
  have w419095 := SymplecticGroup.mem_iff'.1 γ.2
  have row := fun j => w647270 γ (P j)
  obtain ⟨k, hk⟩ := w632540 G.w441847.1 c₀ (u := fun _ => γ.1) c2
  refine ⟨⟨hγ, w915672⟩, fun L => ⟨w915672, by rw [w419095]; exact w696348 _ _, fun j => ⟨row j, fun i =>
    Dvd.dvd.trans ⟨4 * q, by omega⟩ ((B.w602365 γ hγ).2 i j)⟩⟩, k, fun T hT n0 L w763331 => ?_⟩
  have m := (w731638 g r).2 γ P w905775 T hT
  obtain ⟨z, h⟩ := hk _ _ _ m n0
  have h1 : ∀ a, w204465 L c₀ T a = _ := h L _ (by positivity) dvd_rfl
  refine ⟨h1, fun c => funext fun a => ?_⟩
  rw [h1, z (w628060 ⟨16 * L ^ 2, by ring⟩ c), one_mul, w473528, w473528,
    w118672 m.tgt.1 (N := 4 * L) (by omega) (w292825.w151254 (w628060 ⟨M ^ 2, by ring⟩ c) a) (w482830 row a).symm]

theorem w684024 (w841755 : w701186) (w656176 : w378522) (w731638 : w445206) : w785727 := by
  rintro g r M ⟨⟨q, hq⟩, lw, -⟩ σ c₀ T hT T' hT' h0 hz hr
  obtain ⟨c, 𝒯, G, -⟩ := lw g (.inl rfl)
  have B := w841755 g r M c 𝒯 G
  have M0 := G.w441847.1
  have p2 : 0 < 2 * M ^ 2 := by positivity
  obtain ⟨τ₁, u₀, mk, k, w456038, w475049⟩ := G.w670872 σ _ hT.2
  have w824431 := w544862 p2 (k := k) (by
    push_cast; exact w475049.symm.trans (show σ (w810138.w882505 M) = w810138.w882505 M by rw [w810138.w954241.w317357, map_pow]; exact congrArg (· ^ 4) hz))
  obtain ⟨T₁, u, m, -, u1, w780697⟩ := w656176 g r σ T τ₁ u₀ hT mk _ p2
  obtain ⟨s, -, hs⟩ := m.mul _ p2
  have cl := v345744 (((u1 _).trans w456038).symm.subst (motive := (w217070 (2 * M ^ 2) · 1)) (v589684 w824431)) (m.row _) w780697 hs
  obtain ⟨κ, w269957, hκ⟩ := m.val
  have n1 : ∀ c, σ (w228282.co M T c) = κ * w228282.co M T₁ c := fun c => by
    rw [w210605 M0, w210605 M0, hκ M _ p2 dvd_rfl, w118672 m.tgt.1 M0 (cl.v821038 (w845969 c)) (w482830 (m.row _) _)]
  have w617143 : w228282.co M T₁ (none, c₀) ≠ 0 := right_ne_zero_of_mul ((n1 _).symm.trans_ne ((map_ne_zero σ).2 h0))
  have w020316 : w228282.co M T' (none, c₀) ≠ 0 := fun z => by simpa [F.v343061, h0, z] using hr (none, c₀)
  obtain ⟨γ, hγ, rfl⟩ := B.sep T₁ m.tgt T' hT' ⟨_, div_ne_zero w020316 w617143, funext fun c => by
    have := hr c
    rw [F.v343061, F.v343061, map_div₀, n1, n1, mul_div_mul_left _ _ w269957] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, this, div_mul_cancel₀ _ w020316]⟩
  obtain ⟨ε, e0, e1, e2, w033666⟩ : ∃ ε : w467740 (g + r), w419489 ε ∧ w217070 (2 * M) (w769232 ε.1) 1 ∧ v089970 γ.1 T₁ = v089970 ε.1 T₁ ∧
      ∀ i j, (M : ℤ) ∣ ε.1 (w694113 g r (.inl i)) (.inr (Fin.natAdd g j)) := by
    obtain a | ⟨rfl, a⟩ := (B.w602365 γ hγ).1
    · exact ⟨γ, ((B.mem γ).1 hγ).1, a, rfl, (B.w602365 γ hγ).2⟩
    · exact ⟨⟨-γ.1, SymplecticGroup.neg_mem γ.2⟩, fun j => j.elim0, w228789 a, (w680580 _ _).symm, fun _ j => j.elim0⟩
  rw [e2]
  have w066881 : w219914 σ T (v089970 ε.1 T₁) fun N => ε.1 * u N :=
    ((w731638 g r).1 _ _ _ _ m).2.1 _ _ _ ((w731638 g r).2 ε e0 (w628060 ⟨32 * q, by omega⟩ e1) T₁ m.tgt)
  have c2 : w217070 (2 * M) (w769232 (ε.1 * u (2 * M ^ 2))) 1 := w944662 (w628060 (N' := 2 * M ^ 2) ⟨M, by ring⟩
    fun i j => cl.mul ε.1 (w530770 g r i) fun x => (w991100 j x).1) e1
  obtain ⟨k, hk⟩ := w632540 M0 c₀ (u := fun N => ε.1 * u N) c2
  refine ⟨_, w066881, k, fun L N w314287 hN => ⟨fun z => ?_, (hk _ _ _ w066881 h0).2 L N w314287 hN⟩⟩
  have w763331 := Nat.pos_of_dvd_of_pos hN w314287
  have x : w217070 32 (ε.1 * u N) (ε.1 * u (2 * M ^ 2)) := w944662 (w828437 (w066881.w555095 _ _ w314287 ((dvd_mul_right _ _).trans hN)))
    (w066881.w555095 _ _ p2 ⟨4 * q * M, by rw [hq]; ring⟩)
  obtain ⟨t, s1, s2⟩ := w066881.mul _ w763331
  have y := w828437 (w066881.w555095 _ _ w314287 hN)
  have e : w977481 (2 * L) 1 = ex (1 / (32 * L ^ 2 : ℕ)) := congrArg ex (by push_cast; ring)
  rw [e] at z
  have y' : w217070 (32 * L ^ 2) (ε.1 * u N)ᵀ (ε.1 * u (32 * L ^ 2))ᵀ := fun i j => y j i
  refine ⟨w944662 (fun i j => x (w530770 g r i) (w530770 g r j)) (w628060 ⟨4 * q, by omega⟩ c2),
    w944662 (w904567 (w904567 y' (w696348 _ _)) y) (w944662 s2 (w583121 (w544862 w763331 (s1.symm.trans z)) _)),
    fun j => ⟨w066881.row N j, fun i => ?_⟩⟩
  obtain ⟨a, ha⟩ := x (w694113 g r (.inl i)) (.inr (Fin.natAdd g j))
  obtain ⟨b, hb⟩ := cl.mul ε.1 (w694113 g r (.inl i)) (x := .inr (Fin.natAdd g j)) fun _ => Sum.inr_ne_inl
  obtain ⟨d, hd⟩ := w033666 i j
  rw [Matrix.sub_apply] at ha
  have hq' : (M : ℤ) = 64 * q := by omega
  push_cast at ha hb
  exact ⟨2 * a + 8 * q * M * b + 4 * q * d, by linear_combination ha + hb + hd + (2 * M * b + d) * hq'⟩

end w228282.w954241
