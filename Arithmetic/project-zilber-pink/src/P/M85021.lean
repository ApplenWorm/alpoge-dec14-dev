import P.M88753
import P.M78536
import P.M24563
set_option autoImplicit false

noncomputable section
namespace w228282.G
open Matrix Complex w810138
open w810138.w994896 (w864701 L w744042 w902096 w447294 w101995 w792351 w306342 w654583 w684624 v054026 w871141 w646542 w091238 w545402 w862089 w335355 w353593 w943200 w488775 w603971 w184759 w911025)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {σ : ℂ ≃+* ℂ} {T T' : w300491 (g + r)} {u : ℕ → v460876 (g + r) ℤ}

def w624511 {R : Type} (A : v460876 (g + r) R) : w654583 (w613553 g) (Fin r) R := A.submatrix (w694113 g r) (w694113 g r)
theorem w790310 {R : Type} (A : w654583 (w613553 g) (Fin r) R) : w624511 (reindex (w694113 g r) (w694113 g r) A) = A := by ext; simp [w624511]
theorem w842098 {R : Type} [CommRing R] (A B : v460876 (g + r) R) : w624511 (A * B) = w624511 A * w624511 B :=
  (submatrix_mul_equiv _ _ _ _ _).symm
theorem w603103 {R : Type} (A : v460876 (g + r) R) : w769232 A = (w624511 A).toBlocks₁₁ := by ext (i | i) (j | j) <;> rfl
theorem w238731 (i : Fin g) : w694113 g r (.inl (.inl i)) = .inl (Fin.castAdd r i) := rfl
theorem w034486 (i : Fin g) : w694113 g r (.inl (.inr i)) = .inr (Fin.castAdd r i) := rfl
theorem w139922 (i : Fin r) : w694113 g r (.inr (.inl i)) = .inl (Fin.natAdd g i) := rfl
theorem w659903 (i : Fin r) : w694113 g r (.inr (.inr i)) = .inr (Fin.natAdd g i) := rfl
theorem w161664 : w624511 (J (Fin (g + r)) ℤ) = w306342 (Fin r) (J (Fin g) ℤ) := by
  ext ((i | i) | i | i) ((j | j) | j | j) <;> simp [w624511, J, w306342, w238731, w034486, w139922, w659903, one_apply, Fin.ext_iff] <;> omega
theorem w829479 {N : ℕ} {A B : v460876 (g + r) ℤ} : w994896.w217210 N (w624511 A) (w624511 B) ↔ w217070 N A B :=
  ⟨fun h i j => by simpa [w624511] using h ((w694113 g r).symm i) ((w694113 g r).symm j), fun h _ _ => h _ _⟩
theorem w832684 {A : v460876 (g + r) ℤ} :
    w994896.w230929 (w624511 A) ↔ ∀ j, A (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1 := by
  refine forall_congr' fun j => ⟨fun h => funext fun a => ?_, fun h => funext fun a => (congrFun h (w694113 g r a)).trans ?_⟩
  · obtain ⟨a, rfl⟩ := (w694113 g r).surjective a
    exact (congrFun h a).trans (by simp [← w659903, Pi.single_apply])
  · simp [← w659903, Pi.single_apply]
theorem w410411 (τ : w300491 g) (y : w613553 g → ℝ) : w309952 τ y = w864701 τ (v054026 y) := by
  unfold w309952 w864701 w994896.term
  congr 1; ext n; congr 1
  simp [dotProduct, mulVec, w994896.w252276, sub_eq_add_neg, neg_div, v054026]
theorem w249649 (τ : w300491 g) (x y : w613553 g → ℝ) : v269580 τ x y = L (J (Fin g) ℤ) (v054026 x) (w864701 τ) (v054026 y) := by
  rw [v269580, w994896.v043278, w410411, w994896.v407895, ← w994896.w779682, w994896.w647910, w994896.w879750]
  congr 2
  · simp [dotProduct, v054026]
  · ext; simp [v054026, add_comm]
abbrev w375444 (T : w300491 (g + r)) := w744042 (J (Fin g) ℤ) (w864701 (v918804 T)) (v708981 (w340883 T)) (w833695 T)
abbrev v193248 (σ : ℂ ≃+* ℂ) (T T' : w300491 (g + r)) (U : ℕ → w654583 (w613553 g) (Fin r) ℤ) : Prop :=
  w902096 (J (Fin g) ℤ) σ (w864701 (v918804 T)) (w864701 (v918804 T')) (v708981 (w340883 T)) (v708981 (w340883 T')) (w833695 T) (w833695 T') U
theorem w121330 (w747348 : w971503) (hT : T ∈ w982834 g r) (y : w613553 (g + r) → ℚ) : v956908 T y = w375444 T fun a => (y (w694113 g r a) : ℂ) := by
  obtain ⟨x, t, m, rfl⟩ : ∃ (x : w613553 g → ℚ) (t m : Fin r → ℚ), y = Sum.elim x (Sum.elim t (-m)) ∘ (w694113 g r).symm :=
    ⟨fun i => y (w694113 g r (.inl i)), fun i => y (w694113 g r (.inr (.inl i))), fun i => -y (w694113 g r (.inr (.inr i))), by
      ext a; obtain ⟨a | a | a, rfl⟩ := (w694113 g r).surjective a <;> simp⟩
  have e : (fun a => (((Sum.elim x (Sum.elim t (-m)) ∘ (w694113 g r).symm) (w694113 g r a) : ℚ) : ℂ)) =
      w994896.v230723 (v054026 fun i => x i) (fun i => t i) (-fun i => (m i : ℂ)) := by ext (a | a | a) <;> simp [v054026]
  rw [((w747348 g r).1 T hT).1, e, w375444, w994896.w163024, w249649, show v054026 (w340883 T *ᵥ fun j => (m j : ℝ)) = v708981 (w340883 T) *ᵥ fun i => (m i : ℂ) by
    ext; simp [v054026, v708981, mulVec, dotProduct]]
theorem w559752 (w747348 : w971503) (hT : T ∈ w982834 g r) (y : w613553 (g + r) → ℤ) (N : ℕ) :
    (v956908 T fun i => (y i : ℚ) / N) = w375444 T ((N : ℂ)⁻¹ • w684624 (y ∘ w694113 g r)) := by
  rw [w121330 w747348 hT]; congr 1; ext a; simp [w994896.w252276, div_eq_inv_mul]
theorem w593729 (A : v460876 (g + r) ℤ) (y : w613553 (g + r) → ℤ) : (A *ᵥ y) ∘ w694113 g r = w624511 A *ᵥ (y ∘ w694113 g r) := by
  rw [w624511, submatrix_mulVec_equiv]; congr 2; ext; simp
theorem w837297 (w747348 : w971503) (hT : T ∈ w982834 g r) (hT' : T' ∈ w982834 g r) {κ : ℂ} {N N' : ℕ} (a : 0 < N') (b : 2 * N ^ 2 ∣ N')
    {A : v460876 (g + r) ℤ} : (∀ y : w613553 (g + r) → ℤ, σ (v956908 T fun i => (y i : ℚ) / N) = κ * v956908 T' fun i => ((A *ᵥ y) i : ℚ) / N) ↔
      ∀ y, (N : ℂ) • y ∈ w091238 _ → σ (w375444 T y) = κ * w375444 T' (w871141 (w624511 A) *ᵥ y) := by
  have h0 : (N : ℂ) ≠ 0 := by rw [Nat.cast_ne_zero]; rintro rfl; simp at b; omega
  simp only [w559752 w747348 hT, w559752 w747348 hT', w593729, ← w994896.w313727, ← mulVec_smul]
  refine ⟨fun h y ⟨m, hm⟩ => ?_, fun h y => h _ (by rw [smul_inv_smul₀ h0]; exact w994896.w854902 _)⟩
  have := h (m ∘ (w694113 g r).symm)
  rwa [show (m ∘ (w694113 g r).symm) ∘ w694113 g r = m by ext; simp, hm, inv_smul_smul₀ h0] at this
theorem v568448 {N : ℕ} {A : v460876 (g + r) ℤ} {k : ℤ} : w217070 N (Aᵀ * J (Fin (g + r)) ℤ * A) (k • J (Fin (g + r)) ℤ) ↔
    w994896.w217210 N ((w624511 A)ᵀ * w306342 (Fin r) (J (Fin g) ℤ) * w624511 A) (k • w306342 (Fin r) (J (Fin g) ℤ)) := by
  rw [← w829479, w842098, w842098, ← w161664]; rfl
theorem w691357 (w747348 : w971503) (hT : T ∈ w982834 g r) (hT' : T' ∈ w982834 g r) (w555095 : ∀ N N', 0 < N' → N ∣ N' → w217070 N (u N) (u N'))
    (row : ∀ N j, u N (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1)
    (mul : ∀ N : ℕ, 0 < N → ∃ k : ℤ, σ (ex (1 / N)) = ex (k / N) ∧
      w217070 N ((u N)ᵀ * J (Fin (g + r)) ℤ * u N) (k • J (Fin (g + r)) ℤ))
    (val : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ N N' : ℕ, 0 < N' → 2 * N ^ 2 ∣ N' → ∀ y : w613553 (g + r) → ℤ,
      σ (v956908 T fun i => (y i : ℚ) / N) = κ * v956908 T' fun i => ((u N' *ᵥ y) i : ℚ) / N) : v193248 σ T T' fun N => w624511 (u N) :=
  ⟨⟨fun N N' a b => w829479.2 (w555095 N N' a b), fun N h => (mul N h).imp fun _ a => ⟨a.1, v568448.1 a.2⟩,
    val.imp fun _ h => ⟨h.1, fun N N' a b => (w837297 w747348 hT hT' a b).1 (h.2 N N' a b)⟩⟩, fun N => w832684.2 (row N)⟩
theorem w382937 (w747348 : w971503) (m : w219914 σ T T' u) : v193248 σ T T' fun N => w624511 (u N) := w691357 w747348 m.src m.tgt m.w555095 m.row m.mul m.val
theorem w666813 (l1 : v804937) (w747348 : w971503) (hT : T ∈ w982834 g r) (hT' : T' ∈ w982834 g r) (m : v193248 σ T T' fun N => w624511 (u N)) :
    w219914 σ T T' u := by
  obtain ⟨κ, V⟩ := m.am.val
  refine ⟨hT, hT', w353593.2 ⟨hT.2, hT'.2, ?_⟩, fun N N' a b => w829479.1 (m.am.w555095 N N' a b), fun N => w832684.1 (m.row N),
    fun N h => (m.am.mul N h).imp fun _ a => ⟨a.1, v568448.2 a.2⟩, κ, V.1,
    fun N N' a b => (w837297 w747348 hT hT' a b).2 (V.2 N N' a b)⟩
  simp only [w603103]; exact (m.v858588 (w335355 l1 hT'.2) V).2.1
theorem w284002 (l1 : v804937) (w747348 : w971503) (hT : T ∈ w982834 g r) (hT' : T' ∈ w982834 g r) {U : ℕ → w654583 (w613553 g) (Fin r) ℤ}
    (m : v193248 σ T T' U) : w219914 σ T T' fun N => reindex (w694113 g r) (w694113 g r) (U N) :=
  w666813 l1 w747348 hT hT' (by simpa only [w790310] using m)
theorem w924053 (M : ℕ) (τ : w300491 g) (y : w613553 g → ℝ) : v892529 M τ y = w994896.w455360 (J (Fin g) ℤ) (w864701 τ) M (v054026 y) := by
  ext c
  rw [v892529, w249649, w994896.w455360, show (v054026 fun i => ((c i : ℕ) : ℝ) / M) = w994896.w499190 M c by
    ext; simp [v054026, w994896.w499190, w994896.w252276, div_eq_inv_mul]]
theorem w029595 (h : w811979) {τ : w300491 g} (hτ : τ ∈ w499241 g) : w994896.w930055 (J (Fin g) ℤ) (w864701 τ) := by
  refine ⟨fun y hy => ?_, fun N hN y y' hy hy' p => ?_, fun N hN x h0 hx => ?_⟩
  · rw [hy.eq, ← w924053]; exact (h g 2 two_pos dvd_rfl τ hτ).1 _
  · rw [hy.eq, hy'.eq, ← w924053, ← w924053] at p
    obtain ⟨l, e⟩ := (h g _ (by omega) (Dvd.intro _ rfl) τ hτ).2.1 _ _ p
    refine ⟨_, w994896.w854902 l, ?_⟩
    rw [hy'.eq, e]; ext i; apply Complex.ext <;> simp [v054026, w994896.w252276, hy i]
  · obtain ⟨y, p⟩ := (h g _ (by omega) (Dvd.intro _ rfl) τ hτ).2.2.2 x h0 fun k P a b => hx k P a fun y hy => by
      rw [hy.eq, ← w924053]; exact b _
    exact ⟨_, w994896.w602175 y, w924053 _ τ y ▸ p⟩
theorem w462095 {a b : Type} (X : Matrix a b ℝ) : w994896.w178482 (v708981 X) := fun _ _ => ofReal_im _

theorem v008408 (l1 : v804937) (w079641 : v972529) : w874812 := by
  intro g γ
  obtain ⟨τ₀, h0⟩ := (l1 g).2.2.2
  have hs := SymplecticGroup.mem_iff'.1 γ.2
  obtain ⟨e, h1, h2⟩ := w994896.w314672 (w335355 l1 h0) hs
  refine ⟨e, fun h => h1 (w994896.w086589 l1 (N := 1) (Or.inl h)), fun τ hτ => ?_⟩
  obtain ⟨c, hc, h⟩ := w994896.w178939 (w335355 l1 hτ) (w335355 l1 (w994896.w093076 w079641 γ hτ).1) hs (w994896.w093076 w079641 γ hτ).2 h2
  refine ⟨c, hc, fun y => ?_⟩
  rw [w410411, w994896.w510758, ← w994896.w647910, w994896.w779682, h, w249649, show (v054026 fun i => (e i : ℝ) / 2) = (2 : ℂ)⁻¹ • w684624 e by
    ext; simp [v054026, w994896.w252276, div_eq_inv_mul]]
theorem w192269 (l1 : v804937) (w894543 : w907858) (hF : w811979) (w747348 : w971503) : w378522 := by
  intro g r σ T τ' u₀ hT m L₀ hL
  have h := (w353593.1 m).2.2
  obtain ⟨κ, V⟩ := h.val
  obtain ⟨v', s', B, C, a1, a2, a3, w560602, w531508, w142267, a7⟩ := w994896.w428393.lift ⟨⟨_, _, w335355 l1 m.src⟩, ⟨_, _, w335355 l1 m.tgt⟩, h, V,
    w029595 hF m.src, w029595 hF m.tgt⟩ (w462095 (w340883 T)) (w833695 T) hL
  obtain ⟨k, M⟩ := w994896.w285152 h (w335355 l1 m.tgt) V.1 w531508 (fun N hN => w862089.2 (by rw [w142267 N hN])) a7
  obtain ⟨c1, c2, w915672, w905775, -⟩ := (w894543 g r).2.1 τ' m.tgt (v'.map re) s' a2
  have e : v708981 (v'.map re) = v' := by ext i j; apply Complex.ext <;> simp [v708981, a1 i j]
  refine ⟨_, _, w284002 l1 w747348 hT c1 (by rw [v193248, c2, w915672, w905775, e]; exact M), c2, fun N => by rw [w603103, w790310]; rfl,
    fun j => funext fun a => ?_⟩
  obtain ⟨a | a | a, rfl⟩ := (w694113 g r).surjective a <;> simp [← w659903, w447294, w101995, a3, w560602, Pi.single_apply, one_apply]
theorem v271234 (l1 : v804937) (w747348 : w971503) (h : w378522) : w475022 := by
  intro g r M hM G σ hσ T hT
  obtain ⟨τ', u₀, m, k, e, hk⟩ := G σ _ hT.2
  have h2 : 0 < 2 * M ^ 2 := by positivity
  obtain ⟨T', u, m', -, p, q⟩ := h g r σ T τ' u₀ hT m _ h2
  have X := w382937 w747348 m'
  obtain ⟨k', hk', n, -⟩ := X.w086941 w911025 h2
  have z : σ (ex (1 / (2 * M ^ 2 : ℕ))) = ex ((1 : ℤ) / (2 * M ^ 2 : ℕ)) := by push_cast; exact hσ
  have e1 := w862089.1 (w994896.w687887 (g := g) (w994896.w873483 h2 (a := k) (Eq.trans (by push_cast; exact hk.symm) z)))
  have e2 := w994896.w873483 h2 (hk'.symm.trans z)
  have w694113 : w603971 (w624511 (u (2 * M ^ 2))) = 0 := by
    ext i j; simpa [← w659903, Pi.single_apply, w603971, w624511] using congrFun (q j) (w694113 g r (.inl i))
  have w033666 : w184759 (w624511 (u (2 * M ^ 2))) = 0 := by
    ext i j; simpa [← w659903, Pi.single_apply, w184759, w624511] using congrFun (q j) (w228282.w694113 g r (.inr (.inl i)))
  have w574061 : w447294 (J (Fin g) ℤ) (w994896.v201174 g 1) (0 : w772616 g r ℤ) 1 0 = 1 := by simp [w447294, w101995, w994896.w647321]
  have c : w994896.w217210 (2 * M ^ 2) (w624511 (u (2 * M ^ 2))) 1 := w545402.2 ((w545402.1 n).trans (by
    rw [← w574061, w694113, w033666, ← w603103, p, e, ← w994896.v201174]
    simp only [w447294, w994896.w256488, w994896.w280617, w994896.w201583, eq_intCast, e1, e2]))
  obtain ⟨κ, hκ, V⟩ := X.am.val
  have f : ∀ y : w613553 (g + r) → ℚ, (∀ a, ∃ n : ℤ, (n : ℚ) = M * y a) → σ (v956908 T y) = κ * v956908 T' y := fun y hy => by
    choose n hn using hy
    have hz : (M : ℂ) • (fun a => (y (w228282.w694113 g r a) : ℂ)) ∈ w091238 _ :=
      ⟨n ∘ w228282.w694113 g r, funext fun a => show ((n _ : ℤ) : ℂ) = M * (y _ : ℂ) by exact_mod_cast hn _⟩
    rw [w121330 w747348 hT, w121330 w747348 m'.tgt, V M _ h2 dvd_rfl _ hz, w994896.w723844 (w335355 l1 m'.pure.tgt) (X.row _)
      (w574061 ▸ w994896.w248622 _ _ _ _ _) c dvd_rfl hz, map_one, one_mulVec]
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨T', u, m', hT, m'.tgt, κ⁻¹, inv_ne_zero hκ, funext fun c => ?_⟩
  rw [Pi.smul_apply, co, co, f, smul_eq_mul, inv_mul_cancel_left₀ hκ]
  rintro (a | a) <;> refine Fin.addCases (fun i => ?_) (fun j => ?_) a
  · exact ⟨(c.2 (.inl i) : ℕ), by simp [mul_div_cancel₀ _ hM']⟩
  · exact ⟨0, by simp⟩
  · exact ⟨(c.2 (.inr i) : ℕ), by simp [mul_div_cancel₀ _ hM']⟩
  · obtain ⟨_ | p, c⟩ := c
    · exact ⟨0, by simp⟩
    · exact ⟨if j = p.1.1 ∨ j = p.1.2 then -M else 0, by simp⟩

end w228282.G
