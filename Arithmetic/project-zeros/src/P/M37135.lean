module
public import P.M99648
public import P.M64431
public import P.M44968
public import P.M00286
public import P.M08896
public import P.M89056
import P.M30314
import P.M17797
import P.M74183
import P.M26091
import P.M68071
import P.M94734
import P.M85479
import P.M09622
import P.M10674

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

attribute [-instance] w075803.instNeZeroNatHPowValPrime_p

private theorem w866054 {Γ : Type} [Fintype Γ] {E : w131897 → Γ} (h : w369767 E) : w369767 fun o (_ : Unit) => E o := by
  have h' := w063112.w523873 h (Equiv.funUnique Unit Γ).symm
  convert h' using 1
  funext o u
  rfl

private theorem w559891 {m : ℕ} [NeZero m] {τ : ℝ} {E : w131897 → ZMod m} {V : w131897 → ℤ} (h : w239044 τ E V) :
    w098394 τ (fun _ : Unit => E) (fun _ => V) :=
  ⟨w866054 h.1, fun _ => h.2⟩

private theorem w178017.w343307 (w : w178017) (P : Nat.Primes) (n : ℕ) (a : ℕ → ℝ → ℝ≥0)
    (E : Unit → w131897 → ZMod ((P : ℕ) ^ n)) : w.v896483 P n (fun _ : Unit => a) E = w.v439092 P n a (E ()) := by
  unfold w178017.v896483 w381257
  simp [Finset.univ_unique, w360789]

private theorem w781188 {m : ℕ} [NeZero m] {τ : ℝ} {E : w131897 → ZMod m} {V : w131897 → ℤ} (hV : Loc V) (g : w328301)
    (h : w239044 τ E (w205776 g V)) : w239044 τ (w205776 g⁻¹ E) V := by
  refine ⟨h.1.w205776 g⁻¹, ?_⟩
  have hA : Loc fun o => E o ≠ w398963 m (w205776 g V) o := by
    obtain ⟨I, hI⟩ := h.1.1
    obtain ⟨J, w513829⟩ := hV.w205776 g
    refine ⟨I ∪ J, fun o o' ho => ?_⟩
    have h1 : E o = E o' := hI fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi)
    have h2 : w205776 g V o = w205776 g V o' :=
      w513829 fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi)
    simp only [w398963, h1, h2]
  have e : (fun o => w205776 g⁻¹ E o ≠ w398963 m V o) = w205776 g⁻¹ (fun o => E o ≠ w398963 m (w205776 g V) o) := by
    conv_lhs => rw [← w063112.w099624 g⁻¹ V, inv_inv]
    rfl
  rw [e, w428642 g⁻¹ hA]
  exact h.2

private theorem w178017.w841972 (w : w178017) {ω : v052466} {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    (ha : ∀ P ∈ ω.S, w849085 n a) {q : ℕ} [NeZero q] {X : w131897 → ZMod q} (hX : w369767 X) {x : w.A.M.F}
    {e τ ε : ℝ} (h : w.w851305 ω n a X x e τ ε) (g : w328301) : w.w851305 ω n a (w205776 g X) (g • x) e τ ε := by
  have hV : Loc (w136914 X) := by
    obtain ⟨I, hI⟩ := hX.1
    exact ⟨I, fun o o' ho => by
      have h' : X o = X o' := hI ho
      unfold w136914
      rw [h']⟩
  refine v052466.w953472.mono ω h le_rfl fun P hP hQ E hE => ?_
  have h7 : 7 ≤ (P : ℕ) := ω.w899016 P hP
  have w745764 : w239044 τ (w205776 g⁻¹ E) (w136914 X) := w781188 hV g hE
  have hU : w369767 fun o (_ : Unit) => w205776 g⁻¹ E o := w866054 w745764.1
  have hm := w.w989791 P h7 (fun _ : Unit => ha P hP) g hU
  rw [w.w343307, w.w343307] at hm
  simp only [w063112.w099624] at hm
  rw [w484024, ← hm, _root_.dist_smul]
  exact hQ _ w745764

private theorem w539766 (w : w178017) (P : Nat.Primes) (n : ℕ) (a : ℕ → ℝ → ℝ≥0)
    (E : w131897 → ZMod ((P : ℕ) ^ n)) : w.v896483 P n (fun _ : Unit => a) (fun _ => E) = w.v439092 P n a E := by
  simp [w178017.v896483, w381257, w360789]

private theorem w034107 {τ₁ τ₂ h₁ h₂ : ℝ} (w242663 : 0 ≤ τ₁) (hτ : τ₁ ≤ τ₂) (hh₀ : 0 ≤ h₁) (hh : h₁ ≤ h₂) :
    w001460 τ₁ h₁ ≤ w001460 τ₂ h₂ := by
  unfold w001460
  apply Real.sqrt_le_sqrt
  have h1 : τ₁ ^ ((3 : ℝ) / 4) ≤ τ₂ ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow w242663 hτ (by norm_num)
  have h2 : τ₁ * h₁ ≤ τ₂ * h₂ := mul_le_mul hτ hh hh₀ (w242663.trans hτ)
  linarith

private theorem w668816 (w : w178017) {y : w.A.M.F} {R B : ℝ} (hy : IsRat w.d y R B) : w225675 y ≤ R :=
  w936444.w152656 w.A.mass (v155653.IsRat.w046131 hy) hy.range

theorem w178017.v753664.exit {w : w178017} {ω : v052466} {S G : ℝ} (hreg : w913560 ω S G) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : w263960 ω S n fun (_ : Nat.Primes) (_ : Unit) => a) {q : ℕ} [NeZero q]
    (hq : w323743 ω S n fun _ : Unit => q) {B e : ℝ} (hB : B ≤ G) (he₀ : 0 ≤ e) (he : e ≤ 1)
    (h : w.v753664 ω S n (fun (_ : Nat.Primes) (_ : Unit) => a) (fun _ : Unit => q) B e) :
    Nonempty (w.w223076 ω q n a (S ^ 3 + 1) (B + S ^ 30) (Real.sqrt (e + 1 / S) + 1 / S) (v918804 S)
      (Real.sqrt (e + 1 / S) + 1 / S)) := by
  classical
  have hS : 100 ≤ S := hreg.1
  have w903318 : S ^ 50 ≤ G := hreg.2.1
  by_cases w640087 : ∃ X₀ : w131897 → ZMod q, w369767 X₀
  swap
  · have w435720 : ∀ X₀ : w131897 → ZMod q, ¬ w369767 X₀ := fun X₀ hX => w640087 ⟨X₀, hX⟩
    exact ⟨⟨fun _ => 0, fun _ E hE => absurd hE (w435720 E), fun X hX => absurd hX (w435720 X),
      fun X hX => absurd hX (w435720 X), fun X hX => absurd hX (w435720 X), fun X hX => absurd hX (w435720 X)⟩⟩
  obtain ⟨X₀, w640087⟩ := w640087
  have hS0 : (0 : ℝ) < S := by linarith
  have w736210 : 0 ≤ G := le_trans (by positivity) w903318
  have hU₀ : w369767 fun o (_ : Unit) => X₀ o := w866054 w640087
  have hat := h (fun _ => X₀) hU₀
  have ht : w733139 ω S n (fun (_ : Nat.Primes) (_ : Unit) => a) fun _ => w136914 X₀ :=
    w990789 (by linarith) ha hq (X := fun _ => X₀) hU₀
  obtain ⟨y, f, hy, hyz, w029106, w596599, hfd⟩ := hat.w800648 hreg ht (by linarith) (by linarith)
  set Z₀ : w131897 → Unit → ℤ := fun o _ => w136914 X₀ o with w901225
  set z := w831599 Z₀ y with hz
  have w716003 : v050344 Z₀ z := by
    exact v155653.w348128 Z₀ y
  have w990265 : w704569 Z₀ X₀ := fun o o' ho => by
    funext u
    simp only [w901225, w136914, ho]
  have hfix : v050344 X₀ z := w716003.mono w990265
  have w441784 : dist y z ≤ 1 / S := hyz
  set s := Real.sqrt (e + 1 / S) with hs
  have w162504 : 0 < e + 1 / S := by positivity
  have hs0 : 0 < s := Real.sqrt_pos.2 w162504
  have hss : s * s = e + 1 / S := Real.mul_self_sqrt w162504.le
  have w062960 : ω.w953472 s fun P => f P ≤ s := by
    unfold v052466.w953472
    have h1 : ∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P * s ≤
        ∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P * f P :=
      Finset.sum_le_sum fun P hP => by
        have hP' := (Finset.mem_filter.1 hP).2
        exact mul_le_mul_of_nonneg_left (le_of_lt (not_le.1 hP')) (ω.nonneg P)
    have h2 : ∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P * f P ≤ ∑ P ∈ ω.S, ω.w P * f P :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ =>
        mul_nonneg (ω.nonneg P) (w029106 P)
    rw [← Finset.sum_mul] at h1
    have h3 : (∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P) * s ≤ s * s := by linarith
    exact le_of_mul_le_mul_right h3 hs0
  have w599502 : w.w851305 ω n a X₀ z (s + 1 / S) (v918804 S) (s + 1 / S) := by
    refine v052466.w953472.mono ω w062960 (by linarith [one_div_pos.2 hS0]) fun P hP hfP E hE => ?_
    have hd := hfd P hP (fun _ => E) (w559891 hE)
    rw [w.w343307] at hd
    calc dist (w.A.w420401 P z) (w.v439092 P n a E)
        ≤ dist (w.A.w420401 P z) (w.A.w420401 P y) + dist (w.A.w420401 P y) (w.v439092 P n a E) := dist_triangle _ _ _
      _ ≤ dist z y + f P := add_le_add (w586893 P z y) hd
      _ ≤ 1 / S + s := by rw [dist_comm]; linarith
      _ = s + 1 / S := add_comm _ _
  have w000881 := w621449 w640087 hfix
  refine ⟨⟨w963006 X₀ z, w000881.1, fun X hX => ?_, fun X hX => w000881.1.v062926 hX, fun X hX => ?_, fun X hX => ?_⟩⟩
  · obtain ⟨g, rfl⟩ := w369767.conj w640087 hX
    rw [w470654 hfix g, (w099116 g z).2]
    exact v155653.w457976 Z₀ hy.mean
  · obtain ⟨g, rfl⟩ := w369767.conj w640087 hX
    rw [w470654 hfix g]
    refine ⟨g • y, IsRat.g w.w727006 hy g, ?_⟩
    rw [_root_.dist_smul]
    linarith [hs0.le]
  · obtain ⟨g, rfl⟩ := w369767.conj w640087 hX
    rw [w470654 hfix g]
    exact w.w841972 (fun P hP => (ha.1 P hP).1 ()) w640087 w599502 g

theorem w178017.w223076.w557796 {w : w178017} {ω : v052466} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    (ha : w849085 n a) {ϱ : ℝ≥0} (w041845 : ∀ i μ, a i μ ≤ ϱ) {S R B e τ τ' ε : ℝ}
    (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) (hτ : τ ≤ τ') (hτ' : τ' ≤ 1 / 4)
    (w441161 : ∀ X : w131897 → ZMod q, w369767 X → ∀ P ∈ ω.S, ∃ E : w131897 → ZMod ((P : ℕ) ^ n), w239044 τ E (w136914 X))
    (h : Nonempty (w.w223076 ω q n a R B e τ ε)) :
    Nonempty (w.w223076 ω q n a R B (e + 4 * ϱ * w001460 (2 * τ') S) τ' ε) := by
  obtain ⟨ζ⟩ := h
  have w336326 : 0 ≤ 4 * (ϱ : ℝ) * w001460 (2 * τ') S := by
    unfold w001460
    positivity
  refine ⟨⟨ζ.Y, ζ.eqv, ζ.mean, ζ.fix,
    fun X hX => w178017.v090508.mono w (ζ.approx X hX) le_rfl le_rfl (by linarith), fun X hX => ?_⟩⟩
  have hN := ζ.names X hX
  unfold w178017.w851305 at hN ⊢
  refine v052466.w953472.mono ω hN le_rfl ?_
  intro P hP hQ E' w745764
  obtain ⟨E, hE⟩ := w441161 X hX P hP
  have d1 := hQ E hE
  have hpr := w239044.w652197 hE w745764
  have hp0 : 0 ≤ τ := (w063112.w814336 _).trans hE.2
  have w463900 : 0 ≤ (n : ℝ) * Real.log P := by
    have : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (P.2.one_lt.le)
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg this)
  have d2 := w178017.w016761 w P (a := fun _ : Unit => a) (fun _ => ha) (ϱ := (ϱ : ℝ))
    (fun _ m μ => by exact_mod_cast w041845 m μ) (w866054 hE.1) (w866054 w745764.1)
    (τ' := τ + τ') (by linarith) (by linarith) (fun _ => hpr)
  rw [w539766, w539766] at d2
  simp only [Fintype.card_unit, Nat.cast_one, mul_one] at d2
  have hk : w001460 (τ + τ') (n * Real.log P) ≤ w001460 (2 * τ') S :=
    w034107 (by linarith) (by linarith) w463900 (hn P hP)
  have w729198 : (0 : ℝ) ≤ ϱ := ϱ.2
  calc dist (w.A.w420401 P (ζ.Y X)) (w.v439092 P n a E')
      ≤ dist (w.A.w420401 P (ζ.Y X)) (w.v439092 P n a E) + dist (w.v439092 P n a E) (w.v439092 P n a E') :=
        dist_triangle _ _ _
    _ ≤ e + 4 * (ϱ : ℝ) * w001460 (2 * τ') S := by
        have : 4 * (ϱ : ℝ) * w001460 (τ + τ') (n * Real.log P) ≤ 4 * (ϱ : ℝ) * w001460 (2 * τ') S :=
          mul_le_mul_of_nonneg_left hk (by positivity)
        linarith

end w883580
