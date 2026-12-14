import P.M50179
import P.M85116
import P.M24410

noncomputable section

open MvPolynomial w439130.V.w052580

namespace w439130.w772194.v795747.w337283

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n s d : ℕ} {Y₀ Y : v827334 k K}
  {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k}

theorem w658444 {b₀ : Fin (Y₀.M + 1)} {b : Fin (Y.M + 1)} {q : PrimeSpectrum (Y.w667821 b)}
    (ψ : w852357 Y b q →+* ℂ) {z : Fin n → K} {a : Fin n → ℕ} {l : Fin s}
    (hg : ∀ l, (g l).IsHomogeneous d) (hb : Y₀.w667821 b₀ ≤ Y.w667821 b)
    (hloc : w182612 Y₀ Y g d b₀ b q z a l) :
    w332602 ψ (∏ i, z i ^ a i) ≠ 0 ↔ ∃ l', w332602 ψ (w926546 Y₀ g d b₀ l') ≠ 0 := by
  obtain ⟨hz, -, hg0, w506377, w738804⟩ := hloc
  have w188795 : (∏ i, z i ^ a i) / w926546 Y₀ g d b₀ l ∈ Y.w461946 b q := w506377
  have w404885 : ∀ l', w926546 Y₀ g d b₀ l' / (∏ i, z i ^ a i) ∈ Y.w461946 b q := w738804
  have hmem : ∀ l', w926546 Y₀ g d b₀ l' ∈ Y.w461946 b q :=
    fun l' => w175805 Y b q (w929657 hg hb l')
  have hπ : (∏ i, z i ^ a i) ∈ Y.w461946 b q :=
    w988073 _ fun i _ => w526062 (hz i).1 (a i)
  have w452736 : (∏ i, z i ^ a i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hz i).2.1
  have w229887 : w926546 Y₀ g d b₀ l ≠ 0 := div_ne_zero hg0 (pow_ne_zero _ (Y₀.x_ne b₀))
  constructor
  · intro h
    refine ⟨l, fun h0 => h ?_⟩
    have he : (∏ i, z i ^ a i) = (∏ i, z i ^ a i) / w926546 Y₀ g d b₀ l * w926546 Y₀ g d b₀ l :=
      (div_mul_cancel₀ _ w229887).symm
    rw [he, w708117 ψ w188795 (hmem l), h0, mul_zero]
  · rintro ⟨l', h⟩ h0
    refine h ?_
    have he : w926546 Y₀ g d b₀ l' = w926546 Y₀ g d b₀ l' / (∏ i, z i ^ a i) * ∏ i, z i ^ a i :=
      (div_mul_cancel₀ _ w452736).symm
    rw [he, w708117 ψ (w404885 l') hπ, h0, mul_zero]

variable {b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)}

theorem w576356 [Algebra k ℂ] [CharZero k] (hS : w192698 Y₀ Y g d n b₀)
    (D : w001041 Y₀ Y g d b₀) {y : Fin (Y.M + 1) → ℂ}
    (hy : ∀ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), G.IsHomogeneous e → aeval Y.x G = 0 →
      aeval y G = 0) {b : Fin (Y.M + 1)} (hb : y b ≠ 0) :
    ∃ (A : Matrix (Fin D.R) (Fin (n + 1)) ℂ) (Q : Matrix (Fin (n + 1)) (Fin D.P) ℂ)
      (W : Matrix (Fin (n + 1)) (Fin (Y.M + 1)) ℂ) (L : Matrix (Fin (n + 1)) (Fin D.R) ℂ)
      (Q' : Matrix (Fin D.P) (Fin (n + 1)) ℂ), L * A = 1 ∧ Q * Q' = 1 ∧
      (∀ i l, aeval y (D.σ i l) = y b ^ D.e * (A * W) i l) ∧
      (∀ i c, aeval y (D.θ i c) = y b ^ (D.e + D.kf) * (A * Q) i c) ∧
      (∀ c, aeval y (D.u c) = y b ^ (D.kf + 1) * Q 0 c) ∧
      (∀ l, W 0 l = y l / y b) ∧
      (LinearIndependent ℂ (fun m : Fin (n + 1) => fun l => W m l) ↔
        ∃ L, aeval y (D.B L) ≠ 0) := by
  classical
  obtain ⟨φ, hφ⟩ := w859289 Y hy hb
  have w441061 : RingHom.ker φ ≠ ⊤ := by
    intro h
    have h1 : (1 : Y.w667821 b) ∈ RingHom.ker φ := h ▸ Submodule.mem_top
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  obtain ⟨I, w651298, w525960⟩ := Ideal.exists_le_maximal _ w441061
  let q : PrimeSpectrum (Y.w667821 b) := ⟨I, w651298.isPrime⟩
  obtain ⟨ψ, hψ⟩ := w933586 Y φ q w525960
  obtain ⟨z, a, l₀, hloc⟩ := hS.w391324 b q w651298
  obtain ⟨w806956, v, hDz, w886360, w573381, -, ht, hreg⟩ :=
    w887870 hS.trdeg hloc
  have ht' : ∀ m, ∃ t : Y.w667821 b, t ∉ q.asIdeal ∧ (t : K) • v m ∈ w553713 Y₀ Y g d b₀ b := ht
  have w537471 : ∀ w ∈ w553713 Y₀ Y g d b₀ b, ∀ m, v.repr w m ∈ Y.w461946 b q := hreg
  have hz : ∀ i, z i ∈ Y.w461946 b q := fun i => (hloc.1 i).1
  have hunit : ∀ t : Y.w667821 b, t ∉ q.asIdeal → w332602 ψ t ≠ 0 := by
    intro t w710418 h
    rw [w401092 ψ hψ] at h
    exact w710418 (w525960 (RingHom.mem_ker.mpr h))
  have w167635 : ∀ (F : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), F.IsHomogeneous e →
      aeval y F = y b ^ e * w332602 ψ (aeval Y.x F / Y.x b ^ e) := by
    intro F e hF
    rw [w808958 Y hb hφ hF ⟨_, w405404 Y b hF⟩ rfl,
      ← w401092 ψ hψ]
  have w502249 : ∀ l, w332602 ψ (Y.x l / Y.x b) = y l / y b := by
    intro l
    have h := w401092 ψ hψ ⟨_, w834210 Y b l⟩
    rw [hφ (X l) _ (by simp)] at h
    simpa using h
  have hP := w299661 D b w537471
  have hQ := w090336 D b ht'
  have hG := w952464 b ht'
  choose w951282 w262778 w258383 w975158 using w270979 D b ht'
  obtain ⟨w678029, w733085, hR⟩ := w668419 D b w537471
  choose rR hrR using hR
  let A : Matrix (Fin D.R) (Fin (n + 1)) ℂ :=
    Matrix.of fun i m => w332602 ψ (v.repr (w191499 D b i) m)
  let Q : Matrix (Fin (n + 1)) (Fin D.P) ℂ :=
    Matrix.of fun m c => w332602 ψ (w657793 D b c (v m))
  let W : Matrix (Fin (n + 1)) (Fin (Y.M + 1)) ℂ :=
    Matrix.of fun m l => w332602 ψ (w063778 (v m) (Y.x l) / Y.x b)
  let L : Matrix (Fin (n + 1)) (Fin D.R) ℂ :=
    Matrix.of fun m i => w332602 ψ (w258383 m i) / w332602 ψ (w951282 m)
  let Q' : Matrix (Fin D.P) (Fin (n + 1)) ℂ :=
    Matrix.of fun c m => w332602 ψ (rR m c) / w332602 ψ w678029
  refine ⟨A, Q, W, L, Q', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext m m'
    have h1 := congrArg (w332602 ψ) (w975158 m m')
    rw [w773491 ψ _ fun i _ =>
      w863986 (w175805 Y b q (w258383 m i).2) (hP i m')] at h1
    have h2 : (L * A) m m' = (∑ i, w332602 ψ ((w258383 m i : K) * v.repr (w191499 D b i) m')) /
        w332602 ψ (w951282 m) := by
      simp only [L, A, Matrix.mul_apply, Matrix.of_apply, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [w708117 ψ (w175805 Y b q (w258383 m i).2) (hP i m')]
      ring
    rw [h2, h1, Matrix.one_apply]
    split_ifs with h
    · exact div_self (hunit _ (w262778 m))
    · rw [w801865, zero_div]
  · ext m' m
    have h1 := congrArg (w332602 ψ) (hrR m m')
    rw [w773491 ψ _ fun c _ =>
      w863986 (w175805 Y b q (rR m c).2) (hQ c m')] at h1
    have h2 : (Q * Q') m' m = (∑ c, w332602 ψ ((rR m c : K) * w657793 D b c (v m'))) /
        w332602 ψ w678029 := by
      simp only [Q, Q', Matrix.mul_apply, Matrix.of_apply, Finset.sum_div]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [w708117 ψ (w175805 Y b q (rR m c).2) (hQ c m')]
      ring
    rw [h2, h1, Matrix.one_apply]
    split_ifs with h
    · exact div_self (hunit _ w733085)
    · rw [w801865, zero_div]
  · intro i l
    rw [w167635 _ _ (D.w051546 i l), w072592 D b i l (v := v),
      w773491 ψ _ fun m _ => w863986 (hP i m) (hG m l)]
    simp only [A, W, Matrix.mul_apply, Matrix.of_apply]
    congr 1
    exact Finset.sum_congr rfl fun m _ => w708117 ψ (hP i m) (hG m l)
  · intro i c
    rw [w167635 _ _ (D.w871159 i c), w040107 D b i c (v := v),
      w773491 ψ _ fun m _ => w863986 (hP i m) (hQ c m)]
    simp only [A, Q, Matrix.mul_apply, Matrix.of_apply]
    congr 1
    exact Finset.sum_congr rfl fun m _ => w708117 ψ (hP i m) (hQ c m)
  · intro c
    rw [w167635 _ _ (D.w033337 c), w049132 D b w573381 c]
    rfl
  · intro l
    simp only [W, Matrix.of_apply]
    rw [w729367 b w573381 l, w502249]
  · have hζ : ∀ j, w112940 z a j ∈ Y.w461946 b q := by
      intro j
      unfold w112940
      split_ifs
      · exact hz j
      · exact w028028
    have w908846 : (fun m : Fin (n + 1) => fun l => W m l) = fun m =>
        (Fin.cons 1 (fun j => w332602 ψ (w112940 z a j)) : Fin (n + 1) → ℂ) m •
          (Fin.cons (fun l => y l / y b) (fun j l => w332602 ψ (w806956 j (Y.x l / Y.x b))) :
            Fin (n + 1) → Fin (Y.M + 1) → ℂ) m := by
      funext m l
      induction m using Fin.cases with
      | zero =>
        simp only [W, Matrix.of_apply, Fin.cons_zero, one_smul]
        rw [w729367 b w573381 l, w502249]
      | succ j =>
        simp only [W, Matrix.of_apply, Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
        rw [w326650 b w573381 j l, w708117 ψ (hζ j)
          (w886360 j _ (w175805 Y b q (w834210 Y b l)))]
    have w128787 : LinearIndependent ℂ (Fin.cons (fun l => y l / y b)
        (fun j l => w332602 ψ (w806956 j (Y.x l / Y.x b))) : Fin (n + 1) → Fin (Y.M + 1) → ℂ) :=
      w053714 b (div_self hb)
        (fun j => by rw [div_self (Y.x_ne b), Derivation.map_one_eq_zero, w801865])
        (w714679 ψ hunit hDz w886360 hz)
    rw [w908846, w644187 w128787, Fin.forall_fin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ne_eq, one_ne_zero, not_false_eq_true, true_and]
    have hmono := w772877 ψ (a := a) hz
    simp only [ne_eq] at hmono
    rw [hmono]
    have w700477 := w658444 ψ hS.homogeneous (hS.w188066 b) hloc
    simp only [ne_eq] at w700477
    rw [w700477]
    have hB : ∀ L, aeval y (D.B L) =
        y b ^ D.eB * w332602 ψ (aeval Y.x (D.B L) / Y.x b ^ D.eB) := fun L => w167635 _ _ (D.w871772 L)
    have w990265 : (fun L => (Y.x b ^ D.eB)⁻¹ • D.β L) =
        fun L => aeval Y.x (D.B L) / Y.x b ^ D.eB := by
      funext L
      rw [D.w757942, smul_eq_mul, div_eq_inv_mul]
    have w477261 : w685838 Y₀ Y g d (b₀ b) b = Submodule.span (Y.w667821 b)
        (Set.range fun L => aeval Y.x (D.B L) / Y.x b ^ D.eB) := by
      rw [D.w627126 b, w990265]
    constructor
    · rintro ⟨l', hl'⟩
      by_contra hcon
      push Not at hcon
      apply hl'
      have hmem : w926546 Y₀ g d (b₀ b) l' ∈ w685838 Y₀ Y g d (b₀ b) b :=
        Submodule.subset_span ⟨l', rfl⟩
      rw [w477261] at hmem
      refine w727767 ψ (fun L => w405404 Y b (D.w871772 L))
        (fun L => ?_) hmem
      have := hcon L
      rw [hB L] at this
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hb)
    · rintro ⟨L, hL⟩
      by_contra hcon
      push Not at hcon
      apply hL
      have hmem : aeval Y.x (D.B L) / Y.x b ^ D.eB ∈ w685838 Y₀ Y g d (b₀ b) b := by
        rw [w477261]
        exact Submodule.subset_span ⟨L, rfl⟩
      rw [hB L, w727767 ψ
        (fun l' => w929657 hS.homogeneous (hS.w188066 b) l') hcon hmem, mul_zero]

end w439130.w772194.v795747.w337283
