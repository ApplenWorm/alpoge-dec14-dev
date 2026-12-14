import P.M13328
import P.M98738
import P.M11882
import P.M78089
import P.M89334
import P.M53846
import P.M40564

open scoped NNReal BigOperators

noncomputable section

namespace w403962.w982958

open w357961 w357961.w075803 w903466

def w938480 : Prop :=
  ∀ {A : v746865} (d : v622112 A) (y : A.M.F) (R : ℕ) (g : w354531), A.w152852 y → w904492.w327685 y R →
    A.w152852 (g • y) ∧ w904492.w327685 (g • y) R ∧ d.D (g • y) = d.D y

theorem w234580 : w938480 := fun d _ _ g hF hI =>
  ⟨hF.v481252 g, w352097.w028290 hI g, d.w316874 g hF⟩

def w341180 : Prop :=
  ∀ {A : v746865} (d : v622112 A) (y : A.M.F) (R k : ℕ), A.w152852 y → w904492.w327685 y R →
    A.w152852 ((k : ℝ≥0) • y) ∧ w904492.w327685 ((k : ℝ≥0) • y) (k * R) ∧ d.D ((k : ℝ≥0) • y) ≤ k * d.D y

theorem w531030 : w341180 := by
  intro A d y R k hF hI
  refine ⟨hF.smul _, hI.smul k, le_of_eq ?_⟩
  have h := d.w179796 (k : ℝ≥0) 0 y
  rw [w560912.w352774] at h
  rw [h, NNReal.coe_natCast]

def w406769 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → w226370) (z : σ → ℝ) (π p : ℝ) (α : σ) (j : Fin n) (ξ : ℝ≥0),
    z α ∈ S.sizes → w301791 (Z α) (z α) π → S.w954447 + π + p ≤ 1 / 2 →
    ∃ y, A.w152852 y ∧ w904492.w327685 y (⌈(ξ : ℝ) * S.w854715⌉₊ + 1) ∧
      d.D y ≤ ξ * ((1 + S.w355152) * ((j : ℕ) + 1) * S.κ * z α + S.w192396) ∧
      ∀ P ∈ S.w473136, ∀ E, w239044 ((P : ℕ) ^ n) Z E p →
        dist (A.w420401 P y) (S.w515110 P E (Pi.single (α, j) ξ)) ≤ ξ * (S.w262189 + S.w565653
            (S.w954447 + π + p)) + 2

theorem w573057 : w406769 := by
  intro A d n S σ _ _ Z z π p α j ξ hz w512847 hp
  obtain ⟨g, hg⟩ := w634740 (Z α) (z α) π w512847 (S.w261875 _ hz)
  obtain ⟨fL, lL, w444354, hL⟩ := S.lift_spec (z α) hz j
  obtain ⟨y, w971534, w738747, ny, ly⟩ := w352097.w317189 d (fL.v481252 g) ξ
  refine ⟨y, w971534, ly _ (w352097.w028290 lL g), ?_, fun P hP E hE => ?_⟩
  · rw [d.w316874 g fL] at w738747
    exact w738747.trans (mul_le_mul_of_nonneg_left w444354 ξ.coe_nonneg)
  have hζ := S.w026591 P hP
  obtain ⟨E₀, w636585, w949056⟩ := hL P hP
  have loc : Loc (w080701.v339805 (z α) 0) := ⟨_, w080701.w131669 (z α) 0⟩
  have hoff : w587580 (w982874 g
      fun _ : Unit => w080701.v339805 (z α) 0) (fun _ : Unit => Z α) π := by
    simpa [w587580, w982874] using hg
  have w371426 := w847934 _ _ _ _ _ _ (w806348 _ _ _ _ w636585 (fun _ => loc) g) hoff
  have w305471 := w610964 S (fun _ : Unit => Z α) P (fun u => w205776 g (E₀ u))
    (E ∘ w024046.only α) (S.w954447 + π) p (Pi.single ((), j) 1) hP w371426
    (w378540 _ _ _ _ hE (w024046.only α)) (by linarith)
  have hs : (∑ x, ((Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) x : ℝ)) = 1 := by
    rw [← NNReal.coe_sum]; simp
  rw [hs, one_mul, ← hζ.w163620 E₀ _ g w636585.1] at w305471
  have w239453 : S.w515110 P E (Pi.single (α, j) ξ) = ξ • S.w515110 P E (Pi.single (α, j) 1) := by
    rw [← hζ.smul E ξ _ hE.1, ← Pi.single_smul, smul_eq_mul, mul_one]
  have w418967 : A.w420401 P (ξ • A.tow058570.v481252 g (S.lift (z α) j)) =
      ξ • (A.res P).v481252 g (A.w420401 P (S.lift (z α) j)) := by
    rw [v746865.w817772, v746865.w925127]
  have w764905 : dist (A.w420401 P y) (A.w420401 P (ξ • A.tow058570.v481252 g (S.lift (z α) j))) ≤ 2 :=
    ((v746865.w586893 P).dist_le_mul _ _).trans (by simpa using ny)
  have hiso : dist ((A.res P).v481252 g (A.w420401 P (S.lift (z α) j))) (g • S.w515110 P E₀ (Pi.single ((), j)
      1))
      ≤ S.w262189 := by
    rwa [w058570.v050755, ((A.res P).w342734 g).dist_eq]
  have w220495 : dist ((A.res P).v481252 g (A.w420401 P (S.lift (z α) j))) (S.w515110 P E (Pi.single (α, j) 1))
      ≤ S.w262189 + S.w565653 (S.w954447 + π + p) := by
    rw [w024046.w453227 hζ hE.1 (α, j) 1]
    exact (dist_triangle _ _ _).trans (add_le_add hiso w305471)
  calc dist (A.w420401 P y) (S.w515110 P E (Pi.single (α, j) ξ))
      ≤ 2 + ξ * (S.w262189 + S.w565653 (S.w954447 + π + p)) := by
        refine (dist_triangle _ (A.w420401 P (ξ • A.tow058570.v481252 g (S.lift (z α) j))) _).trans
          (add_le_add w764905 ?_)
        rw [w418967, w239453, w903466.v039638]
        exact mul_le_mul_of_nonneg_left w220495 ξ.coe_nonneg
    _ = ξ * (S.w262189 + S.w565653 (S.w954447 + π + p)) + 2 := add_comm _ _

def w070772 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → w226370) (z : σ → ℝ) (π p : ℝ) (a : σ × Fin n → ℝ≥0) (r : ℕ),
    (∀ α, z α ∈ S.sizes ∧ w301791 (Z α) (z α) π) → (∀ x, ⌈(a x : ℝ) * S.w854715⌉₊ + 1 ≤ r) →
    Fintype.card (σ × Fin n) * r ≤ S.w128037 → S.w954447 + π + p ≤ 1 / 2 →
    ∃ y, A.w152852 y ∧ w904492.w327685 y (Fintype.card (σ × Fin n) * r) ∧
        d.D y ≤ w340560 S z a ∧
      w660772 S Z a y
          ((∑ x, (a x : ℝ)) * (S.w262189 + S.w565653 (S.w954447 + π + p)) + Fintype.card (σ ×
              Fin n) *
              (2 + S.w675907)) p
        (2 * w340560 S z a / S.η)

theorem w458137 : w070772 := by
  intro A d n S σ _ _ Z z π p a r w512847 hr hcard hπ
  choose y w971534 ly w157196 ry using fun x : σ × Fin n =>
    w573057 S Z z π p x.1 x.2 (a x) (w512847 x.1).1 (w512847 x.1).2 hπ
  obtain ⟨Y, err, w061016, hY⟩ := w700974.w495990 d y S.w872210 (r := r) S.w366885 w971534
    (fun x => (ly x).v558824 (hr x)) Finset.univ (by rwa [Finset.card_univ])
  rw [Finset.card_univ] at w061016
  have hD : ∑ x, d.D (y x) + Fintype.card (σ × Fin n) * (2 * S.w888671 * (S.w128037 : ℝ) ^
      2) ≤
      w340560 S z a := by
    have := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => w157196 x
    rw [w340560]
    linarith
  obtain ⟨B, hB, w926297⟩ := w580846 S err (w340560 S z a) S.η
    hY.w354834 S.w890138 fun s => by
      have := hY.height s
      rw [Finset.card_univ] at this
      linarith [d.w285291 hY.fin]
  refine ⟨Y, hY.fin, w061016, ?_, B, hB, fun P hP w982678 E hE => ?_⟩
  · have h0 := hY.height ∅
    simp only [Finset.sum_empty, add_zero, Finset.card_univ] at h0
    linarith
  have hζ := S.w026591 P hP
  have w396909 : S.w515110 P E 0 = 0 := by
    simpa using hζ.smul E 0 0 hE.1
  have w418967 := hY.red P (fun w => S.w515110 P E w) (fun x => Pi.single x (a x)) w396909
    fun u v => hζ.add E u v hE.1
  rw [Finset.univ_sum_single a, Finset.card_univ] at w418967
  have w220495 : ∑ x, dist (A.w420401 P (y x)) (S.w515110 P E (Pi.single x (a x))) ≤
      (∑ x, (a x : ℝ)) * (S.w262189 + S.w565653 (S.w954447 + π + p)) + Fintype.card (σ × Fin n)
          * 2 := by
    refine (Finset.sum_le_sum fun x _ => ry x P hP E hE).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsq : √(8 * (S.w128037 : ℝ) * err P) ≤ S.w675907 :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (w926297 P hP w982678) (by positivity))
  calc dist (A.w420401 P Y) (S.w515110 P E a) ≤ _ := w418967
    _ ≤ _ := add_le_add w220495 (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _))
    _ = _ := by ring

end w403962.w982958
