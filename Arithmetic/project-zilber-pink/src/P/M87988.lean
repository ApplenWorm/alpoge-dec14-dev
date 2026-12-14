import P.M35649
import P.M77392
import P.M81562
import P.M87340

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace w399838.w909238.w927134
open MvPolynomial w399838.K w399838.K.P Metric w399838.w561525
open w810138 (w478944)
variable {κ μ : Type} [Fintype κ] [Fintype μ] [DecidableEq κ] {k d R : ℕ} {Y : Set (κ → ℂ)} {Y' : Set (μ → ℂ)}

def v958648 (c : μ × w463224 κ k → ℂ) (m : μ) : MvPolynomial κ ℂ := w855738 fun w => c (m, w)
def w269440 (g : w463224 κ d → ℂ) (q : (κ → ℂ) × (κ → ℂ)) : ℂ :=
  ∑ i, (∑ w, g w * ((w i).1 : ℂ) * ∏ l, q.1 l ^ ((w l).1 - (Finsupp.single i 1 : κ →₀ ℕ) l)) * q.2 i
theorem w870435 (g : w463224 κ d → ℂ) (x v : κ → ℂ) : ∑ i, eval x (pderiv i (w855738 g)) * v i = w269440 g (x, v) :=
  Finset.sum_congr rfl fun i _ => by simp [w855738, w097175, pderiv_monomial, eval_monomial, Finsupp.prod_fintype]
theorem w964807 (g : w463224 κ d → ℂ) : (w855738 g).IsHomogeneous k ↔ ∀ w, (w097175 w).degree ≠ k → g w = 0 := by
  refine ⟨fun h w n => (w873893 g w).symm.trans (h.coeff_eq_zero n), fun h m n => ?_⟩
  by_cases q : m ∈ Set.range (w097175 : w463224 κ d → _)
  · obtain ⟨w, rfl⟩ := q
    exact by_contra fun e => n ((w873893 g w).trans (h w fun q => e (by rw [Finsupp.degree_eq_weight_one] at q; exact q)))
  · exact (n (w137568 g q)).elim
theorem w676961 (h : vanishingIdeal ℂ Y = Ideal.span {f ∈ vanishingIdeal ℂ Y | f.totalDegree ≤ d}) {x} (m : x ∈ Y) (v : κ → ℂ) :
    (∀ G ∈ vanishingIdeal ℂ Y, ∑ i, eval x (pderiv i G) * v i = 0) ↔
      ∀ g : w463224 κ d → ℂ, (∀ y, y ∈ Y → eval y (w855738 g) = 0) → w269440 g (x, v) = 0 := by
  refine ⟨fun u g z => (w870435 g x v).symm.trans (u _ z), fun u G z => ?_⟩
  rw [h] at z
  suffices eval x G = 0 ∧ _ from this.2
  induction z using Submodule.span_induction with
  | mem f t => exact ⟨t.1 x m, w063568 t.2 ▸ (w870435 _ x v).trans (u _ ((w063568 t.2).symm ▸ t.1))⟩
  | zero => simp
  | add f g _ _ a b => simp only [map_add, add_mul, Finset.sum_add_distrib, a, b, add_zero, and_self]
  | smul f g _ a => simp only [smul_eq_mul, Derivation.leibniz, map_add, map_mul, a.1, mul_zero, zero_mul, add_zero, mul_assoc,
      ← Finset.mul_sum, a.2, and_self]

theorem w828313 (b : w524132 R) (n : Fintype.card κ ≤ R) (n' : Fintype.card μ ≤ R) (l : k ≤ R) (y : w671894 R (· ∈ Y)) (y' : w671894 R (· ∈ Y')) :
    w671894 (A 6 R) fun c : μ × w463224 κ k → ℂ => w767388 Y Y' k (v958648 c) := by
  have w747348 : w524132 (A 1 R) := b.trans (P.w214441 1 R)
  have I := by
    have : w219439 (w407511 b) (Fintype.card κ) 0 := ⟨n⟩
    have := (w673381.v376620 (s := w407511 b) y).comp
    exact ((v783589.w001567 Unit κ (A 1 R) (fun p => p.2 ∈ Y) () w747348 (Nat.zero_le _) (n.trans (P.w214441 1 R)) (w078961 b)).2 _ (Set.mem_insert _ _)).1
  rw [w541192] at I
  have w623347 : w524132 (A 5 R) := b.trans (P.w214441 5 R)
  have : w219439 (w407511 w623347) R 0 := ⟨P.w214441 5 R⟩
  have : w219439 (w407511 w623347) (Fintype.card κ) 0 := ⟨n.trans (P.w214441 5 R)⟩
  have : w219439 (w407511 w623347) (Fintype.card μ) 0 := ⟨n'.trans (P.w214441 5 R)⟩
  have : w219439 (w407511 w623347) k 0 := ⟨l.trans (P.w214441 5 R)⟩
  have := (w673381.v376620 (s := w407511 w623347) y).comp
  have := (w673381.v376620 (s := w407511 w623347) y').comp
  have h1 : v921748 ℂ (w407511 w623347) (fun p : (μ × w463224 κ k → ℂ) × (κ → ℂ) => v644959 (v958648 p.1) p.2) 30 :=
    v921748.v694194 (f := fun p m => eval p.2 (w855738 fun w => p.1 (m, w))) ⟨o097893 _ _ _, v132842 _ _⟩ fun _ => rfl
  have h2 : ∀ d [w219439 (w407511 w623347) d 0], v921748 ℂ (w407511 w623347) (fun p : (w463224 κ d → ℂ) × (κ → ℂ) × (κ → ℂ) => w269440 p.1 p.2) 30 := fun d _ =>
    ⟨o097893 _ _ _, by unfold w269440; exact v132842 _ _⟩
  have := v921748.comp₂ (g := fun (c : μ × w463224 κ k → ℂ) x => v644959 (v958648 c) x) h1
  have := v921748.comp₂ (g := fun g (q : (κ → ℂ) × (κ → ℂ)) => w269440 g q) (h2 k)
  have := v921748.comp₂ (g := fun g (q : (κ → ℂ) × (κ → ℂ)) => w269440 g q) (h2 (A 5 R))
  have h3 : w673381 w864701 (w407511 w623347) (fun _ (q : (κ → ℂ) × (κ → ℂ)) => ∀ g : w463224 κ (A 5 R) → ℂ, (∀ y, y ∈ Y → eval y (w855738 g) = 0) →
      w269440 g q = 0) 60 := ⟨o097893 _ _ _, w946645 _ _⟩
  obtain ⟨T, hT⟩ : ∃ T : (κ → ℂ) × (κ → ℂ) → Prop, ∀ q, T q ↔ ∀ g : w463224 κ (A 5 R) → ℂ, (∀ y, y ∈ Y → eval y (w855738 g) = 0) →
      w269440 g q = 0 := ⟨_, fun _ => .rfl⟩
  have := (h3.v694194 (S' := fun _ q => T q) fun _ => hT).comp
  have h4 : w673381 w864701 (w407511 w623347) (fun _ (c : μ × w463224 κ k → ℂ) => (∀ m w, (w097175 w).degree ≠ k → c (m, w) = 0) ∧
      ((∀ x, x ∈ Y → v644959 (v958648 c) x ∈ Y') ∧ ∀ q, q ∈ Y' → ∃ x, x ∈ Y ∧ v644959 (v958648 c) x = q) ∧
      (∀ x, x ∈ Y → ∀ x', x' ∈ Y → (∃ s : ℂ, ¬s = 0 ∧ v644959 (v958648 c) x' = s • v644959 (v958648 c) x) → ∃ s : ℂ, ¬s = 0 ∧ x' = s • x) ∧
      ∀ q : (κ → ℂ) × (κ → ℂ), q.1 ∈ Y → T q → (∀ m, w269440 (fun w => c (m, w)) q = 0) → q.2 = 0) 99 := ⟨o097893 _ _ _, w402775 _ _⟩
  refine w377051 (h4.v694194 (S' := fun _ c => w767388 Y Y' k (v958648 c)) fun _ c => ⟨fun g => ⟨fun m => (w964807 _).1 (g.hom m), ⟨fun x m => g.im ▸ ⟨x, m, rfl⟩, fun q m => by rwa [← g.im] at m⟩,
    g.inj, fun q m t z => g.w729444 _ m _ ((w676961 I m _).2 ((hT q).1 t)) fun j => (w870435 _ _ _).trans (z j)⟩, fun ⟨g1, g2, w731638, w969539⟩ =>
    ⟨fun m => (w964807 _).2 (g1 m), Set.Subset.antisymm (Set.image_subset_iff.2 g2.1) g2.2, w731638, fun x m w t z =>
      w969539 (x, w) m ((hT _).2 ((w676961 I m _).1 t)) fun j => (w870435 _ _ _).symm.trans (z j)⟩⟩).h ((w102175 w623347 99).trans_eq (w541192 1 5 R))

theorem v957874 (x : κ → ℂ) (m : μ) : ∃ P : MvPolynomial (μ × w463224 κ k) ℂ, ∀ c, eval c P = v644959 (v958648 c) x m :=
  ⟨∑ w, X (m, w) * C (∏ i, x i ^ (w i).1), fun c => by simp [v644959, v958648, w759373]⟩

theorem small (w754461 : w322647) (w345994 : w176990) (b : w524132 R) (n : Fintype.card κ ≤ R) (n' : Fintype.card μ ≤ R) (l : k ≤ R) (y : w671894 R (· ∈ Y))
    (y' : w671894 R (· ∈ Y')) (z : 0 ∉ Y') {a₀} (g₀ : w767388 Y Y' k a₀) (w510753 : ∀ c : ℂ → μ × w463224 κ k → ℂ, DifferentiableOn ℂ c (ball 0 1) →
      (∀ t ∈ ball (0 : ℂ) 1, w767388 Y Y' k (v958648 (c t))) → ∀ x ∈ Y, ∃ e : ℂ, HasDerivAt (fun t => v644959 (v958648 (c t)) x) (e • v644959 (v958648 (c 0)) x) 0) :
    ∃ a : μ → MvPolynomial κ ℂ, (∀ m, (a m).IsHomogeneous k ∧ v071449 (A 90 R) (a m)) ∧ ∀ x ∈ Y, w478944 (v644959 a₀ x) (v644959 a x) := by
  have G := w828313 b n n' l y y'
  obtain ⟨c₀, rfl⟩ : ∃ c₀ : μ × w463224 κ k → ℂ, a₀ = v958648 c₀ :=
    ⟨fun p => (a₀ p.1).coeff (w097175 p.2), funext fun m => (w063568 (g₀.hom m).totalDegree_le).symm⟩
  have B : ∀ j, w524132 (A j R) := fun j => b.trans (P.w214441 j R)
  have w537204 : ∀ j, 6 ≤ j → w673381 w864701 (w407511 (B j)) (fun _ (c : μ × w463224 κ k → ℂ) => w767388 Y Y' k (v958648 c)) 9 ∧ (∀ m, v921748 ℂ (w407511 (B j))
      (fun p : (μ × w463224 κ k → ℂ) × (κ → ℂ) => v644959 (v958648 p.1) p.2 m) 30) ∧ w219439 (w407511 (B j)) (v811181 ℂ (μ × w463224 κ k → ℂ)) 9 ∧
      w219439 (w407511 (B j)) (Fintype.card κ) 0 ∧ w219439 (w407511 (B j)) k 0 := fun j o => by
    have : w219439 (w407511 (B j)) (Fintype.card κ) 0 := ⟨n.trans (P.w214441 j R)⟩
    have : w219439 (w407511 (B j)) (Fintype.card μ) 0 := ⟨n'.trans (P.w214441 j R)⟩
    have : w219439 (w407511 (B j)) k 0 := ⟨l.trans (P.w214441 j R)⟩
    exact ⟨⟨o097893 _ _ _, w377051 G ((w599283 o R).trans ((w407511 (B j)).up (Nat.zero_le 9)))⟩, fun m =>
      v921748.v694194 (f := fun p : (μ × w463224 κ k → ℂ) × (κ → ℂ) => eval p.2 (w855738 fun w => p.1 (m, w))) ⟨o097893 _ _ _, v132842 _ _⟩ fun _ => rfl, ⟨o097893 _ _ _⟩, inferInstance, inferInstance⟩
  have val : ∀ x ∈ Y, w436018 ℂ (A 16 R) x → ∀ i j, v644959 (v958648 c₀) x j ≠ 0 → w123946 (A 20 R) (v644959 (v958648 c₀) x i / v644959 (v958648 c₀) x j) := fun x m s i j e => by
    obtain ⟨w456038, w475049, _, _, _⟩ := w537204 16 (by omega)
    have := w456038.comp
    have := v921748.comp₂ (g := fun (c : μ × w463224 κ k → ℂ) x => v644959 (v958648 c) x i) (w475049 i)
    have := v921748.comp₂ (g := fun (c : μ × w463224 κ k → ℂ) x => v644959 (v958648 c) x j) (w475049 j)
    have D : w671894 (A 1 (A 16 R)) fun p : (κ → ℂ) × ℂ => ∃ c : μ × w463224 κ k → ℂ, w767388 Y Y' k (v958648 c) ∧ ¬v644959 (v958648 c) p.1 j = 0 ∧
      p.2 * v644959 (v958648 c) p.1 j = v644959 (v958648 c) p.1 i := w078961 (B 16)
    have c1 : v811181 ℂ (κ → ℂ) ≤ A 1 (A 16 R) := w294069 (B 16) _
    have c2 : v811181 ℂ ℂ ≤ A 1 (A 16 R) := w294069 (B 16) _
    rw [w541192] at D c1 c2
    have := ((v783589.w180934 _ _ _ (B _) c1 c2 _ D () x (v644959 (v958648 c₀) x i / v644959 (v958648 c₀) x j) ⟨c₀, g₀, e, div_mul_cancel₀ _ e⟩).2 ?_).1
    · rw [w541192] at this
      exact w541192 1 19 R ▸ v783589.w761550.1 _ _ _ (B _) (c1.trans (w599283 (by omega) R)) (c2.trans (w599283 (by omega) R)) _ _
        (w914524 s (w599283 (by omega) R)) this ()
    by_contra t
    obtain ⟨P, p2⟩ := v957874 (k := k) x i
    obtain ⟨Q, w105579⟩ := v957874 (k := k) x j
    obtain ⟨γ, r2, w080042, e1, w773159⟩ := w754461 _ _ _ P Q (B _) G (by simpa only [p2, w105579] using t)
    obtain ⟨e, h⟩ := w510753 γ r2 w080042 x m
    simp only [p2, w105579] at w773159 e1
    exact w773159 ((((hasDerivAt_pi.1 h i).div (hasDerivAt_pi.1 h j) e1).deriv).trans (by simp only [Pi.smul_apply, smul_eq_mul]; ring))
  obtain ⟨w456038, w475049, _, _, _⟩ := w537204 20 (by omega)
  have := w456038.comp
  have : ∀ p : {p : (κ → ℂ) × ℂ × μ × μ // w436018 ℂ (A 20 R) p.1 ∧ w123946 (A 20 R) p.2.1 ∧ p.2.1 * v644959 (v958648 c₀) p.1 p.2.2.2 = v644959 (v958648 c₀) p.1 p.2.2.1},
      w673381 w864701 (w407511 (B 20)) (fun _ (c : Unit × (μ × w463224 κ k → ℂ)) => p.1.2.1 * v644959 (v958648 c.2) p.1.1 p.1.2.2.2 = v644959 (v958648 c.2) p.1.1 p.1.2.2.1) 50 := by
    rintro ⟨⟨x, w, i, j⟩, s1, s2, -⟩
    have : w779472 ℂ (w407511 (B 20)) x 0 := ⟨s1⟩
    have : w779472 ℂ (w407511 (B 20)) w 0 := ⟨fun _ => s2⟩
    have := v921748.comp₂ (g := fun (c : μ × w463224 κ k → ℂ) x => v644959 (v958648 c) x i) (w475049 i)
    have := v921748.comp₂ (g := fun (c : μ × w463224 κ k → ℂ) x => v644959 (v958648 c) x j) (w475049 j)
    exact ⟨o097893 _ _ _, w946645 _ _⟩
  have D := w078961 (B 20) (h := w673381.v873474 (S := fun _ (c : Unit × (μ × w463224 κ k → ℂ)) => w767388 Y Y' k (v958648 c.2)) (h' := w673381.w370989 (h := this)))
  have c1 : v811181 ℂ (μ × w463224 κ k → ℂ) ≤ A 1 (A 20 R) := w294069 (B 20) _
  have c2 : Fintype.card κ * k ≤ A 1 (A 20 R) := w294069 (B 20) _
  rw [w541192] at D c1 c2
  obtain ⟨c, ⟨g, h⟩, r⟩ := (v783589.w180934 Unit _ _ (B _) (Nat.zero_le _) c1 _ D () () c₀ ⟨g₀, fun p => p.2.2.2⟩).1
  rw [w541192] at r
  have s := v783589.w761550.1 _ _ _ (B _) (Nat.zero_le _) (c1.trans (w599283 (by omega) R)) _ _ (fun j => Empty.elim j) r
  rw [w541192] at s
  have nz : ∀ {a}, w767388 Y Y' k a → ∀ x ∈ Y, ∃ j, v644959 a x j ≠ 0 := fun g x m => Function.ne_iff.1 fun e => z (g.im ▸ ⟨x, m, e⟩)
  refine ⟨v958648 c, fun m => ⟨g.hom m, w584807 (fun w => w203318 (s ((m, w), ())) (w599283 (by omega) R)) (c2.trans (w599283 (by omega) R))⟩, fun x m => ?_⟩
  have w544947 : ∀ i j, v644959 (v958648 c₀) x i * v644959 (v958648 c) x j = v644959 (v958648 c₀) x j * v644959 (v958648 c) x i := fun i j => by
    obtain ⟨_, _, _, _, _⟩ := w537204 6 le_rfl
    have := w345994 κ (A 7 R) (· ∈ Y) (v958648 c₀ i * v958648 c j - v958648 c₀ j * v958648 c i) (B _) (n.trans (P.w214441 _ R)) (w933837 y (P.w214441 _ R))
      ((((g₀.hom i).mul (g.hom j)).sub ((g₀.hom j).mul (g.hom i))).totalDegree_le.trans ((w294069 (B 6) _).trans_eq (w541192 1 6 R)))
      (fun x m s => ?_) x m
    · rw [map_sub, map_mul, map_mul, sub_eq_zero] at this
      exact this
    rw [w541192] at s
    obtain ⟨o, e⟩ := nz g₀ x m
    have u := fun i => h ⟨(x, _, i, o), w914524 s (w599283 (by omega) R), val x m s i o e, div_mul_cancel₀ _ e⟩
    have u1 := u i
    have w780697 := u j
    simp only [v644959] at u1 w780697 e
    rw [map_sub, map_mul, map_mul, ← u1, ← w780697]
    ring
  obtain ⟨o, e⟩ := nz g₀ x m
  obtain ⟨o', e'⟩ := nz g x m
  refine ⟨v644959 (v958648 c) x o / v644959 (v958648 c₀) x o, div_ne_zero (fun q => mul_ne_zero e e' ((w544947 o o').trans (by rw [q, mul_zero]))) e, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff e, mul_comm, w544947, mul_comm]

end w399838.w909238.w927134
