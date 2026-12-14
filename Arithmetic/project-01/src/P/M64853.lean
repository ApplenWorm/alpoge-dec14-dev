import P.M21575
import P.M39788
import P.M55780
import P.M01284
import P.M06372
import P.M82021

namespace w595962

open w242173.K w974679 v834990 MvPolynomial Height Module Function Set

variable {g N c k r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {F Λ : Type} [Field F] [NumberField F] {i : F →+* ℂ}
  {t : Λ → V (Fin g)} {x : Λ → w529675 (Fin g) N → F} {μ : ℝ} {f : Option (Fin g) → w529675 (Fin g) N}

theorem w620269 (N₀ : N ≠ 0) (hN : Even N) : v924004 g N := fun Ω h a z => by
  obtain ⟨m, rfl⟩ := hN.two_dvd
  have m₀ : m ≠ 0 := right_ne_zero_of_mul N₀
  have m₁ : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m₀
  let s (u : Fin 2) : Fin (2 * m) := ⟨u * m, Nat.mul_lt_mul_of_pos_right u.2 m₀.bot_lt⟩
  have e (b : w529675 (Fin g) 2) : v749107 (s ∘ b.1, s ∘ b.2) = v749107 b := by ext <;> simp [v749107, s, mul_div_mul_right _ _ m₁]
  refine w157150 g Ω h a (_root_.funext fun I => Eq.trans ?_ (congrFun z fun j => (s ∘ (I j).1, s ∘ (I j).2)))
  exact congrArg Matrix.det (Matrix.ext fun j l => by simp only [Matrix.submatrix_apply, v761929, Matrix.of_apply, e])

variable (N Ω f) in
def w026923 : Prop :=
  ∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n, Q.IsHomogeneous n → (∀ a, eval (v779970 N Ω a ∘ f) Q = 0) → Q = 0

theorem w920457 (h : w421579 Ω) (N₀ : N ≠ 0) (hN : Even N) : ∃ f, w026923 N Ω f :=
  w445927 (p := v779970 N Ω) (v761929 N Ω) (w031822 h hN id) (fun n Q => w602587 g N n Ω Q h)
    fun a => ne_iff.1 (w620269 N₀ hN Ω h a)

variable (N Ω t k) in
def w304857 : Prop := ∀ (Q : MvPolynomial (w529675 (Fin g) N) ℂ) n, n ≤ k → Q.IsHomogeneous n →
  (∀ l, eval (v779970 N Ω (t l)) Q = 0) → ∀ a, eval (v779970 N Ω a) Q = 0

theorem w304857.w777818 (dense : w304857 N k Ω t) (hk : w100696 g N ≤ k) (h : w421579 Ω) (N₀ : N ≠ 0)
    (hN : Even N) (free : w026923 N Ω f) (hx : ∀ l, v760179 i (x l) (v779970 N Ω (t l))) (μ₀ : 0 ≤ μ)
    (low : ∀ l, logHeight (x l) ≤ μ) : ∃ ρ : w529675 (Fin g) N → (Fin (w100696 g N) → Option (Option (Fin g))) → F,
      logHeight (fun s : _ × _ => ρ s.1 s.2) ≤ w748248 g N * (μ + finrank ℚ F) ∧ ∀ b ∉ range f,
        (∀ a, eval (v779970 N Ω a) (map i (w399135 f b (ρ b))) = 0) ∧
          ∃ a, eval (v779970 N Ω a) (pderiv b (map i (w399135 f b (ρ b)))) ≠ 0 := by
  obtain ⟨E, hE⟩ : ∃ E : w529675 (Fin g) N → Option (Option (Fin g)) → _, E = fun b o => o.elim b f := ⟨_, rfl⟩
  choose Q Q₀ hQ w573381 using fun b => w261796 h hN N₀ (E b)
  rw [w748248]
  generalize w100696 g N = d at *
  choose R hR hw hs using fun b =>
    w396139 (w031822 h hN (E b)) none (by subst hE; exact free) _ (Q b) (Q₀ b) (hQ b) (w573381 b)
  choose ρ w288486 w468430 w099963 w353073 using fun b => w725685 i (q := fun a => v779970 N Ω a ∘ E b) (t := t)
    (x := fun l => x l ∘ E b) μ₀ (fun l => (hx l).imp fun c hc => ⟨hc.1, congrArg (· ∘ E b) hc.2⟩)
    (fun l => (logHeight_comp_le _ _).trans (low l)) (fun u hu a => by
      have := dense _ _ hk (w534223 (f := f) b u)
      simp only [w399135, map_sum, map_mul, map_prod, eval_C, eval_X] at this
      subst hE
      exact this hu a) (hR b) (hw b) (hs b)
  subst hE
  refine ⟨ρ, ((w862901 ρ w099963).trans (Finset.sum_le_sum fun b _ => w353073 b)).trans ?_, fun b hb => ?_⟩
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_option,
      Fintype.card_option, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_pow]
    generalize (g + 2) ^ d = n
    generalize N ^ g * N ^ g = s
    push_cast
    nlinarith [show (0 : ℝ) ≤ s * n * (n * μ + d * finrank ℚ F) by positivity,
      show (0 : ℝ) ≤ d * (μ + finrank ℚ F) by positivity]
  · have e : map i (w399135 f b (ρ b)) =
        rename (fun o : Option (Option (Fin g)) => o.elim b f) (∑ m, C (i (ρ b m)) * ∏ j, X (m j)) := by
      simp only [w399135, map_sum, map_mul, map_prod, rename_C, rename_X, map_C, map_X]
    simp only [e, eval_rename, w574179 hb]
    exact ⟨w288486 b, w468430 b⟩

theorem w304857.v279909 (dense : w304857 N k Ω t) (h : w421579 Ω) (hN : Even N) (free : w026923 N Ω f)
    (hx : ∀ l, v760179 i (x l) (v779970 N Ω (t l))) {D : MvPolynomial (w529675 (Fin g) N) F} {d T : ℕ}
    (hD : D.IsHomogeneous d) (D₀ : ∃ a, eval (v779970 N Ω a) (map i D) ≠ 0) (hk : T + d ≤ k) :
    w974679.v527894 r T f {y | y ∈ range x ∧ eval y D ≠ 0} := fun S hS hH => by
  by_contra! all
  choose! w hw using fun H m => (hH H m).2
  refine Finset.prod_ne_zero_iff.2 (fun H m => (hH H m).1) (MvPolynomial.funext fun y => ?_)
  rw [map_zero]
  refine w011285.w234218 (S := (· ∘ f) '' {y | y ∈ range x ∧ eval y D ≠ 0}) (T := univ)
    (fun Q n hn hQ z y _ => ?_) ⟨_, IsWeightedHomogeneous.prod S _ w hw⟩ ((totalDegree_finsetProd S _).trans hS)
    (fun u hu => ?_) (fun j l => y (j, l)) fun _ => mem_univ _
  · have hom := hQ.rename_isHomogeneous (f := f)
    rw [map_injective i i.injective ((free _ n (hQ.map i) fun a => by_contra fun ne => ?_).trans (map_zero _).symm),
      map_zero]
    obtain ⟨a, ha⟩ := w676693 h hN id (hom.map i) (hD.map i)
      ⟨a, by rwa [map_rename, eval_rename]⟩ D₀
    refine ha (dense _ _ (by omega) ((hom.map i).mul (hD.map i)) (fun l => ?_) a)
    rw [← map_mul, (hx l).w712243 (hom.mul hD), map_mul, eval_rename]
    exact mul_eq_zero.2 (or_iff_not_imp_right.2 fun ne => z _ ⟨_, ⟨⟨l, rfl⟩, ne⟩, rfl⟩)
  · choose y hy e using hu
    obtain ⟨H, m, z⟩ := all y hy
    rw [map_prod]
    exact Finset.prod_eq_zero m (by simpa only [← e, comp_apply] using z)

def w552354 (g N r : ℕ) : ℕ := v929803 (w748248 g N) g N + r * N ^ (2 * g) + r + w748248 g N + 1

def w820816 (e : ℕ → ℕ) (g N r : ℕ) : ℕ := bound e (w552354 g N r) + (N ^ (2 * g) + 1) * w100696 g N

def w315285 (g N : ℕ) : ℕ := (v929803 (w748248 g N) g N + 1) * w748248 g N + 1

theorem w304857.w908409 {e : ℕ → ℕ} {s : ℕ → ℝ} {τ : ℝ} (dense : w304857 N (w820816 e g N r) Ω t)
    (w290733 : w360382 F e s) (hτ : ∀ m < bound e (w552354 g N r), s m ≤ τ) (w464261 : w545929 g N c) (h : w421579 Ω)
    (N₀ : N ≠ 0) (hN : Even N) (hx : ∀ l, v760179 i (x l) (v779970 N Ω (t l))) (μ₀ : 0 ≤ μ)
    (low : ∀ l, logHeight (x l) ≤ μ) {y : w529675 (Fin g) N → F} (hy : v760179 i y (w071700 N Ω)) :
    r * (logHeight y - c * finrank ℚ F) ≤ w315285 g N * (μ + finrank ℚ F) + τ := by
  classical
  obtain ⟨f, free⟩ := w920457 h N₀ hN
  obtain ⟨ρ, hz, hρ⟩ := dense.w777818 (le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))) h N₀ hN free
    hx μ₀ low
  have hk : w100696 g N ≤ w748248 g N := Nat.le_add_left _ _
  rw [w820816] at dense
  generalize w100696 g N = d at ρ hz hρ hk dense
  have inj : Injective f := fun i j o => X_injective (R := ℂ) (sub_eq_zero.1 (free _ 1
    ((isHomogeneous_X ℂ i).sub (isHomogeneous_X ℂ j)) fun a => by simp [o]))
  have w512847 : Fintype.card (w529675 (Fin g) N × (Fin d → Option (Option (Fin g)))) ≤ v929803 (w748248 g N) g N := by
    rw [Fintype.card_prod, w002451, Fintype.card_fun, Fintype.card_option, Fintype.card_option, Fintype.card_fin,
      Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hk)
  have hom (b) := w534223 (f := f) b (ρ b)
  have main := w929280 (n := w552354 g N r) (r := r) (R := w960936 d f) (z := fun s : _ × _ => ρ s.1 s.2)
    (η := logHeight y - c * finrank ℚ F) w290733 inj (by rw [w002451, w552354]; omega) (by rw [w552354]; omega)
    (fun b _ => w151438 (by rw [w552354]; omega) b) μ₀ (by
      rintro _ ⟨⟨l, rfl⟩, ne⟩
      rw [map_prod, Finset.prod_ne_zero_iff] at ne
      have z (b) (hb : b ∉ range f) := And.intro (((hx l).w712243 (hom b)).1 ((hρ b hb).1 _))
        (ne ⟨b, hb⟩ (Finset.mem_univ _))
      simp only [w769981]
      refine ⟨w112724 z, low l, fun v w573381 => ?_⟩
      obtain ⟨κ, hκ, q⟩ := hx l
      have := w248517 i hκ z w573381 (v761929 N Ω (t l)) fun b hb j => by
        rw [← q, ← v639402]
        exact w602587 g N d Ω _ h ((hom b).map i) (hρ b hb).1 _ j
      have := w464261 F i Ω (t l) y _ _ h hy (hx l)
        ⟨_, fun o => w620269 N₀ hN Ω h (t l) (this.trans (by rw [o, zero_smul])), this⟩
      rw [Fintype.card_option, Fintype.card_fin]
      push_cast
      linarith)
    (dense.v279909 h hN free hx (IsHomogeneous.prod Finset.univ (fun b : {b // b ∉ range f} =>
      pderiv b.1 (w399135 f b.1 (ρ b))) _ fun b _ => (hom b).pderiv)
      ((w031822 h hN id {b // b ∉ range f} _ fun b => ⟨⟨_, ((hom b).map i).pderiv⟩, (hρ b b.2).2⟩).imp
        fun a ha => by simpa only [map_prod, Finset.prod_ne_zero_iff, ← pderiv_map, comp_id] using fun b _ => ha b) (by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← w002451]
      exact add_le_add_right (Nat.mul_le_mul ((Fintype.card_subtype_le _).trans le_self_add) (Nat.sub_le _ _)) _)) hτ
  have := mul_le_mul (add_le_add_left (Nat.cast_le (α := ℝ).2 w512847) 1) hz (logHeight_nonneg _) (by positivity)
  rw [w315285]
  push_cast
  linarith [show (0 : ℝ) ≤ finrank ℚ F by positivity]

end w595962
