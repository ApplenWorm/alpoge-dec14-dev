import P.M85021
set_option autoImplicit false

noncomputable section
namespace w228282.G
open Matrix Complex w810138
open w810138.w994896 (w864701 L w744042 w902096 w447294 w101995 w792351 w306342 w654583 w684624 v054026 w871141 w646542 w091238 w545402 w862089 w335355 w353593 w943200 w488775 w603971 w184759 w911025)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {σ : ℂ ≃+* ℂ} {T T' : w300491 (g + r)} {u : ℕ → v460876 (g + r) ℤ}

def v083616 {a b : Type} (X : Matrix a b ℚ) : Matrix a b ℂ := X.map (Rat.castHom ℂ)
theorem w307899 {a b : Type} (X : Matrix a b ℚ) : v708981 (w343542 X) = v083616 X := by ext; simp [v708981, w343542, v083616]
theorem w393787 {a b : Type} (X : Matrix a b ℤ) : v083616 (X.map Int.cast) = w646542 X := by ext; simp [w646542, v083616]
theorem w728465 {a b c : Type} [Fintype b] (X : Matrix a b ℚ) (Y : Matrix b c ℚ) : v083616 (X * Y) = v083616 X * v083616 Y := Matrix.map_mul
theorem w203413 {a b c : Type} [Fintype b] (X : Matrix a b ℝ) (Y : Matrix b c ℝ) : v708981 (X * Y) = v708981 X * v708981 Y :=
  Matrix.map_mul (f := ofRealHom)
theorem w315169 {a b : Type} (q : ℚ) (X : Matrix a b ℚ) : v083616 (q • X) = (q : ℂ) • v083616 X := by ext; simp [v083616]
theorem w494560 {a b : Type} (X Y : Matrix a b ℚ) : v083616 (X + Y) = v083616 X + v083616 Y := by ext; simp [v083616]
theorem w642257 {a b : Type} (X Y : Matrix a b ℚ) : v083616 (X - Y) = v083616 X - v083616 Y := by ext; simp [v083616]
theorem w865829 {a b : Type} {X Y : Matrix a b ℚ} (h : v083616 X = v083616 Y) : X = Y := by
  ext i j; exact (Rat.castHom ℂ).injective (congrFun (congrFun h i) j)
theorem w211988 {a b : Type} {X Y : Matrix a b ℝ} (h : v708981 X = v708981 Y) : X = Y := by
  ext i j; exact ofReal_injective (congrFun (congrFun h i) j)
theorem w183088 : v083616 (J (Fin g) ℚ) = w871141 (J (Fin g) ℤ) := by rw [← w994896.w851439]; exact w393787 _
theorem w649150 : v708981 (J (Fin g) ℝ) = w871141 (J (Fin g) ℤ) := by rw [← w994896.w879750]; exact w994896.w779682 _
theorem w377508 {a b : Type} [Fintype a] [Fintype b] (X : Matrix a b ℚ) : w488775 fun _ => v083616 X := by
  obtain ⟨N, hN, m, h⟩ := w994896.w272588 fun p : a × b => X p.1 p.2
  exact ⟨N, hN, fun _ => ⟨Matrix.of fun i j => m (i, j), by ext i j; exact (congrFun h (i, j)).symm⟩⟩
theorem w068695 {a b : Type} {X : Matrix a b ℂ} (h : w488775 fun _ => X) : ∃ Y, X = v083616 Y := by
  obtain ⟨D, hD, h⟩ := h
  obtain ⟨Z, e⟩ := h 0
  exact ⟨(D : ℚ)⁻¹ • Z.map Int.cast, by
    rw [w315169, w393787, ← e, Rat.cast_inv, Rat.cast_natCast, inv_smul_smul₀ (by exact_mod_cast hD.ne')]⟩
theorem w458292 (γ : v460876 g ℚ) (b : w772616 g r ℚ) (c : w599178 r ℚ) : w624511 (v083616 (v453658 γ b c)) = w792351 (J (Fin g) ℤ) (v083616 γ) (v083616 b) (v083616 c) := by
  have : w624511 (v453658 γ b c) = w101995 γ b (-(bᵀ * J (Fin g) ℚ * γ)) 1 (c - (2 : ℚ)⁻¹ • (bᵀ * J (Fin g) ℚ * b)) := by
    rw [v453658, w683382, w790310, w101995, one_smul]
  refine (congrArg v083616 this).trans ((w994896.w280617 _ _ _ _ _ _).trans ?_)
  rw [w792351, map_one, ← w183088]
  congr 1 <;> (ext; simp [v083616, mul_apply])
theorem w828416 (w079641 : v972529) (w894543 : w907858) (hT : T ∈ w982834 g r) {γ : v460876 g ℚ} (hγ : γ ∈ symplecticGroup (Fin g) ℚ) (b : w772616 g r ℚ)
    {c : w599178 r ℚ} (hc : c.IsSymm) : w913766 (v453658 γ b c) T ∈ w982834 g r ∧ v918804 (w913766 (v453658 γ b c) T) = w913766 γ (v918804 T) ∧
      v708981 (w340883 (w913766 (v453658 γ b c) T)) = v083616 γ * v708981 (w340883 T) + v083616 b ∧ w833695 (w913766 (v453658 γ b c) T) = w833695 T + (v083616 c + (2 : ℂ)⁻¹ •
        ((v083616 γ * v708981 (w340883 T))ᵀ * w871141 (J (Fin g) ℤ) * v083616 b - (v083616 b)ᵀ * w871141 (J (Fin g) ℤ) * (v083616 γ * v708981 (w340883 T)))) := by
  obtain ⟨a1, a2, -⟩ := (w894543 g r).1 T hT
  have e := ((w894543 g r).2.1 (v918804 T) hT.2 (w340883 T) _ a2).2.2.2.2 γ hγ b c hc
  rw [a1] at e
  have w419095 : (w343542 c + (2 : ℝ)⁻¹ • w601501 (w343542 b) (toR γ * w340883 T)).IsSymm := (hc.map _).add (IsSymm.smul (by
    generalize toR γ * w340883 T = q
    simp [IsSymm, w601501, J_transpose, Matrix.mul_assoc, sub_eq_add_neg, add_comm]) _)
  obtain ⟨c1, c2, w915672, w905775, -⟩ := (w894543 g r).2.1 _ (w994896.w982188 w079641 hγ hT.2).1 (toR γ * w340883 T + w343542 b) _ (a2.add (w419095.map ofReal))
  have x : v083616 γ * v708981 (w340883 T) = v708981 (toR γ * w340883 T) := by rw [w203413, ← w307899]; rfl
  rw [e, x]
  refine ⟨c1, c2, (congrArg v708981 w915672).trans ?_, w905775.trans (congrArg _ ?_)⟩
  · ext; simp [v708981, w343542, v083616]
  · rw [← w649150]
    generalize toR γ * w340883 T = q
    ext; simp [v708981, w343542, v083616, w601501, mul_apply]
theorem w245889 (w894543 : w907858) (hT : T ∈ w982834 g r) (hT' : T' ∈ w982834 g r) (a : v918804 T = v918804 T') (b : v708981 (w340883 T) = v708981 (w340883 T'))
    (c : w833695 T = w833695 T') : T = T' := by
  rw [← ((w894543 g r).1 T hT).1, a, w211988 b, c, ((w894543 g r).1 T' hT').1]
theorem w979898 {G : ℕ} {u u' : ℕ → v460876 G ℤ} (c : ∀ N N', 0 < N' → N ∣ N' → w217070 N (u N) (u N'))
    (c' : ∀ N N', 0 < N' → N ∣ N' → w217070 N (u' N) (u' N')) {α β : v460876 G ℚ}
    (h : w943200 fun K => w871141 (u' K) * v083616 α - v083616 β * w871141 (u K)) : w502244 u u' α β := by
  obtain ⟨D, A, hD, hA⟩ := w994896.w542386 α
  obtain ⟨E, B, hE, hB⟩ := w994896.w542386 β
  refine ⟨E * D, (E : ℤ) • A, (D : ℤ) • B, by positivity, by rw [w994896.w475960, hA, smul_smul]; norm_cast,
    by rw [w994896.w475960, hB, smul_smul, mul_comm]; norm_cast, fun N hN => ?_⟩
  obtain ⟨K, hK, h⟩ := h N hN
  have p : 0 < K * N := by positivity
  obtain ⟨Z, e⟩ := h (K * N) p (Dvd.intro _ rfl)
  have a : w646542 A = (D : ℂ) • v083616 α := by rw [← w393787]; exact (congrArg v083616 hA).trans (w315169 _ _)
  have b : w646542 B = (E : ℂ) • v083616 β := by rw [← w393787]; exact (congrArg v083616 hB).trans (w315169 _ _)
  have := w545402.1 (w994896.w845623 (A := u' (K * N) * (E : ℤ) • A) (B := (D : ℤ) • B * u (K * N)) (N := N)
    (Z := (E * D : ℤ) • Z) (by
      simp only [w994896.w110250, w994896.w177119, a, b, smul_comm (N : ℂ), ← e, mul_smul_comm, smul_mul_assoc]
      change _ • _ • (w871141 _ * _) - _ • _ • (_ * w871141 _) = _
      push_cast; module))
  rw [map_mul, map_mul, ← w545402.1 (c N _ p (Dvd.intro_left _ rfl)), ← w545402.1 (c' N _ p (Dvd.intro_left _ rfl)),
    ← map_mul, ← map_mul] at this
  exact w545402.2 this
theorem w654697 (A B C D : v460876 (g + r) ℂ) : w624511 (A * B - C * D) = w624511 A * w624511 B - w624511 C * w624511 D := by
  rw [← w842098, ← w842098]; rfl
theorem w908601 {a b : Type} [Fintype a] {N : ℕ} {X Y : Matrix a a ℤ} (h : w994896.w028843 N X Y) (D : Matrix a b ℤ) :
    w994896.w028843 N (Dᵀ * X * D) (Dᵀ * Y * D) := w862089.2 (by simp only [Matrix.map_mul]; rw [w862089.1 h])
theorem w964578 {X : ℕ → v460876 (g + r) ℂ} (h : w943200 fun K => w624511 (X K)) : w943200 X :=
  (h.w942729 (fun i _ => (w694113 g r).symm i) fun _ j => (w694113 g r).symm j).congr fun K _ => by ext; simp [w624511]
theorem w695427 {α : v460876 g ℚ} (hα : α ∈ symplecticGroup (Fin g) ℚ) {D : ℕ} (hD : 0 < D) {A : v460876 g ℤ}
    (hA : v886128 A = (D : ℚ) • α) : Aᵀ * J (Fin g) ℤ * A = ((D : ℤ) ^ 2) • J (Fin g) ℤ ∧ v083616 α = (D : ℂ)⁻¹ • w871141 A :=
  ⟨w994896.w423111 (by
    rw [w994896.w231131, w994896.w231131, w994896.w466126, w994896.w475960, w994896.w851439, hA, transpose_smul, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, SymplecticGroup.mem_iff'.1 hα, smul_smul, ← sq]; norm_cast), by
    rw [show w871141 A = (D : ℂ) • v083616 α from (w393787 A).symm.trans ((congrArg v083616 hA).trans (w315169 _ _)),
      inv_smul_smul₀ (by exact_mod_cast hD.ne')]⟩
theorem w168255 (l1 : v804937) (w079641 : v972529) (w066881 : w867821) (w894543 : w907858) (hF : w811979) (w747348 : w971503) : w493547 := by
  intro g r σ T T' T'' u u'' α hα m m''
  obtain ⟨γ, hγ, b, c, hc, rfl⟩ := (((w066881 g r).1 ℚ).1 α).1 hα
  obtain ⟨a1, a2, a3, w560602⟩ := w828416 w079641 w894543 m.src hγ b hc
  obtain ⟨β, hβ, ⟨D, A, B, hD, hA, hB, w265582⟩, e⟩ := w994896.w559952 l1 w079641 g σ _ _ _ _ _ γ hγ m.pure (a2 ▸ m''.pure)
  obtain ⟨b', hb'⟩ : ∃ b', v708981 (w340883 T'') = v083616 β * v708981 (w340883 T') + b' := ⟨_, (add_sub_cancel _ _).symm⟩
  obtain ⟨c', hc'⟩ : ∃ c', w833695 T'' = w833695 T' + (c' + (2 : ℂ)⁻¹ • ((v083616 β * v708981 (w340883 T'))ᵀ * w871141 (J (Fin g) ℤ) * b' -
    b'ᵀ * w871141 (J (Fin g) ℤ) * (v083616 β * v708981 (w340883 T')))) := ⟨w833695 T'' - w833695 T' - _, by rw [sub_add_cancel, add_sub_cancel]⟩
  have sc : c'.IsSymm := by
    have hO : (w871141 (J (Fin g) ℤ))ᵀ = -w871141 (J (Fin g) ℤ) := by rw [← w994896.w425287, J_transpose, map_neg]
    rw [← add_assoc, ← sub_eq_iff_eq_add, ← sub_eq_iff_eq_add'] at hc'
    rw [← hc']
    refine (((w894543 g r).1 _ m''.tgt).2.1.sub (IsSymm.smul ?_ _)).sub ((w894543 g r).1 _ m.tgt).2.1
    generalize v083616 β * v708981 (w340883 T') = q
    simp [IsSymm, hO, Matrix.mul_assoc, sub_eq_add_neg, add_comm]
  obtain ⟨p1, p2, w042049⟩ := w994896.w121750 (w335355 l1 m.pure.src) (w335355 l1 m''.pure.src) (w335355 l1 m.pure.tgt) (w335355 l1 m''.pure.tgt)
    (w029595 hF m''.pure.src) (w029595 hF m''.pure.tgt) (w382937 w747348 m) (w382937 w747348 m'') hD (w695427 hγ hD hA).1
    (by rw [a2, ← w994896.w510758, hA, w994896.w310661, smul_mul_assoc, mul_smul_comm, (w994896.w982188 w079641 hγ m.pure.src).2])
    (w695427 hβ hD hB).1 (by simp only [← w603103]; exact w265582) (w695427 hγ hD hA).2 (w695427 hβ hD hB).2 (w462095 _) (w462095 _)
    (w462095 _) (w377508 b) (w377508 c) (hc.map _) sc a3 w560602 hb' hc'
  obtain ⟨b', rfl⟩ := w068695 p1
  obtain ⟨c', rfl⟩ := w068695 p2
  have sc' : c'.IsSymm := w865829 sc
  obtain ⟨d1, d2, d3, w485701⟩ := w828416 w079641 w894543 m.tgt hβ b' sc'
  exact ⟨_, (((w066881 g r).1 ℚ).1 _).2 ⟨β, hβ, b', c', sc', rfl⟩, w979898 m.w555095 m''.w555095 (w964578 (w042049.congr fun K _ =>
      (w654697 _ _ _ _).trans (by rw [w458292, w458292]; rfl))),
    w245889 w894543 m''.tgt d1 (e.trans d2.symm) (hb'.trans d3.symm) (hc'.trans w485701.symm)⟩
theorem w112256 (l1 : v804937) (w079641 : v972529) (w066881 : w867821) (w894543 : w907858) (w747348 : w971503) (γ : w467740 (g + r)) (hγ : w419489 γ) (h4 : w217070 4 (w769232 γ.1) 1)
    (hT : T ∈ w982834 g r) : w219914 (RingEquiv.refl ℂ) T (v089970 γ.1 T) fun _ => γ.1 := by
  obtain ⟨w837989, γ₀, -, -, e0, -⟩ := (w066881 g r).2.2.1 γ hγ
  obtain ⟨δ, hδ, b, c, hc, e⟩ := (((w066881 g r).1 ℚ).1 _).1 w837989
  obtain rfl : v886128 γ₀.1 = δ := by rw [← (((w066881 g r).1 ℚ).2.2 δ hδ b c).1, ← e, e0]; rfl
  obtain ⟨a1, a2, a3, w560602⟩ := w828416 w079641 w894543 hT hδ b hc
  rw [← e, ← (w079641 _).1] at a1 a2 a3 w560602
  obtain ⟨κ, hκ, h⟩ := w994896.w367788 l1 w079641 γ₀ (τ := v918804 T) hT.2 (w994896.w086589 l1 (N := 2) (Or.inl (e0 ▸ h4)))
  have q0 : v083616 (v886128 γ₀.1) = w871141 γ₀.1 := w393787 _
  have e1 : w871141 (w624511 γ.1) = w792351 (J (Fin g) ℤ) (w871141 γ₀.1) (v083616 b) (v083616 c) := by
    rw [← q0, ← w458292, ← e]; exact congrArg w624511 (w393787 γ.1).symm
  refine w666813 l1 w747348 hT a1 ⟨w994896.w198603 ?_ ⟨κ, hκ, fun y => ?_⟩, fun _ j => funext fun a => ?_⟩
  · have := congrArg w624511 (SymplecticGroup.mem_iff'.1 γ.2)
    rwa [w842098, w842098, w161664] at this
  · rw [a2, a3, w560602, e1, q0, w792351, w994896.w899849 w911025 (by
      rw [← w994896.w425287, ← map_mul, ← map_mul, SymplecticGroup.mem_iff'.1 γ₀.2]), ← (w079641 _).1, w744042, w744042, w994896.v043278,
      w994896.v043278, h]
    ring
  · refine Int.cast_injective (α := ℂ) ((congrFun (congrFun e1 _) a).trans ((congrFun (w994896.w248622 _ _ _ _ _ j) a).trans ?_))
    simp [Pi.single_apply]
theorem w194068 (l1 : v804937) (w894543 : w907858) (w747348 : w971503) (m : w219914 σ T T' u) {r' : ℕ} (D : Matrix (Fin r) (Fin r') ℤ) :
    ∃ u', w219914 σ (pull (D.map Int.cast) T) (pull (D.map Int.cast) T') u' ∧
      ∀ N, w769232 (u' N) = w769232 (u N) ∧ (u' N).submatrix (w694113 g r' ∘ .inl) (w694113 g r' ∘ .inr ∘ .inr) =
        (u N).submatrix (w694113 g r ∘ .inl) (w694113 g r ∘ .inr ∘ .inr) * D := by
  have X := w382937 w747348 m
  obtain ⟨κ, V⟩ := X.am.val
  obtain ⟨-, h, l⟩ := X.v858588 (w335355 l1 m.pure.tgt) V
  have p : ∀ T ∈ w982834 g r, _ := fun T hT => (w894543 g r').2.1 (v918804 T) hT.2 (w340883 T * w343542 (D.map Int.cast))
    ((v708981 (w343542 (D.map Int.cast)))ᵀ * w833695 T * v708981 (w343542 (D.map Int.cast))) (by
      simp [IsSymm, ((w894543 g r).1 T hT).2.1.eq, Matrix.mul_assoc])
  obtain ⟨a1, a2, a3, w560602, -⟩ := p T m.src
  obtain ⟨c1, c2, w915672, w905775, -⟩ := p T' m.tgt
  obtain ⟨k, M⟩ := w994896.w285152 h (w335355 l1 m.pure.tgt) V.1 (fun N N' a b => by
      have x : w994896.w028843 N (w603971 (w624511 (u N))) (w603971 (w624511 (u N'))) := fun i j => X.am.w555095 N N' a b _ _
      have y : w994896.w028843 N (w184759 (w624511 (u N))) (w184759 (w624511 (u N'))) := fun i j => X.am.w555095 N N' a b _ _
      simp only [w862089, Matrix.map_mul, w862089.1 x, w862089.1 y, and_self])
    (fun N hN => by
      obtain ⟨-, -, -, -, x⟩ := X.w086941 w911025 hN
      have := w908601 x D
      simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, transpose_mul, transpose_transpose,
        Matrix.mul_assoc] using this) (l.pull D)
  refine ⟨_, w284002 l1 w747348 a1 c1 (by rw [v193248, a2, a3, w560602, c2, w915672, w905775, w203413, w203413, w307899, w393787]; exact M),
    fun N => ⟨by rw [w603103, w603103, w790310]; rfl, ?_⟩⟩
  exact (congrArg w603971 (w790310 _)).trans rfl

end w228282.G
