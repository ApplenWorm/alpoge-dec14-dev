import P.M36181
import P.M02956
import P.M42568
import P.M18682

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w399838.w346362
open w581521 Matrix w581521.L MvPolynomial w399838.K w399838.w693945 w399838.w651187 w399838.w561525.w253274
open w810138 (v460876 w613553 w529675 w478944 v886128 toR w163463 w814753 w499241)
open w561525 (w119390 w145145 w933837)
open w569026.w725121 (w484330 w441847)
attribute [local irreducible] w399838.A
variable {g R : ℕ} {D : w063846}
theorem w525304 (w125672 : w167898) {ρ π} (s : w234091.w568521 (g := g) D ρ π) (w774495 : w524132 R) (nR : D.n ≤ R) (w011638 : g ≤ R) (h1 : ∀ i, w599178 R (ρ (Pi.single i 1)))
    {τ} (m : τ ∈ w499241 g) (c : w145145 D R (π τ)) : w268332 τ (A 30 R) := by
  obtain ⟨⟨hy, cm⟩, al⟩ := c
  choose K w456038 using fun i => (s.2.2.1 (Pi.single i 1)).1 ⟨Pi.single i 1, funext fun j => by by_cases e : j = i <;> simp [w684624, e]⟩
  have w475049 : ∀ i p q, |K i p q| ≤ R := fun i p q => by simpa [w456038, v886128] using (w718058 (h1 i p q)).2
  have : R ≤ R := le_rfl
  have : A 9 R ≤ A 9 R := le_rfl
  have : A 12 R ≤ A 12 R := le_rfl
  have : Fintype.card (Fin D.n) ≤ R := (Fintype.card_fin _).trans_le nR
  have : Fintype.card (w613553 g) ≤ A 1 R := by rw [Fintype.card_sum, Fintype.card_fin]; exact w693945.ad w774495 (v381367 w011638) (v381367 w011638)
  let U : Set (v460876 g ℤ) := {M | (∃ x ∈ D.v804134 (π τ), v886128 M = ρ x) ∧ ∀ p q, |M p q| ≤ A 12 R}
  have w067924 : ∀ M ∈ U, ∀ M' ∈ U, M * M' = M' * M := by
    rintro M ⟨⟨x, u, e⟩, -⟩ M' ⟨⟨x', u', e'⟩, -⟩
    refine w810138.w645496.T.w423111 ?_
    rw [w810138.w645496.T.w231131, w810138.w645496.T.w231131, e, e', ← sub_eq_zero, ← s.2.2.2.1, w860166.1 (w234091.w566471.w183834.1 cm u') x u, map_zero]
  have sp : w810138.w040329 τ ∈ Submodule.span ℝ ((fun M : v460876 g ℤ => M.map (Int.cast : ℤ → ℝ)) '' U) := by
    generalize e : Submodule.span ℝ ((fun M : v460876 g ℤ => M.map (Int.cast : ℤ → ℝ)) '' U) = W
    rw [s.2.2.2.2.2 τ m]
    refine W.smul_mem _ ((w934931 (W := W.comap (Fintype.linearCombination ℝ fun i => toR (ρ (Pi.single i 1))))).2 (fun x u => ?_)
      (w958473 hy).2.2)
    have := w234091.w475849.v777704 (W := (W.restrictScalars ℚ).comap (Fintype.linearCombination ℚ fun i => toR (ρ (Pi.single i 1))))
      (w125672 D R _ w774495 nR al cm) (fun a u l => e ▸ Submodule.subset_span ⟨of fun p q => ∑ i, a i * K i p q, ⟨⟨_, u, by
        rw [pi_eq_sum_univ' (w684624 a), map_sum]
        ext p q
        simp only [map_smul, w456038]
        simp [v886128, w684624, Matrix.sum_apply]⟩, fun p q => (w403997 fun i => w188406 (l i) (w475049 i p q)).trans (Int.ofNat_le.2 (by repeat' first | exact v381367 ‹_› | exact up ‹_› | exact w220534 w774495 (by decide) | with_reducible first | apply w693945.ad w774495 | apply v665522 w774495 | apply w857491 w774495))⟩,
          Matrix.ext fun p q => by simp [Fintype.linearCombination_apply, Matrix.sum_apply, w456038, w684624, toR, v886128, Rat.smul_def]⟩) u
    rw [Submodule.mem_comap, Fintype.linearCombination_apply]
    simp only [w729349, Rat.cast_smul_eq_qsmul]
    exact this
  have j : ∀ p q, |J (Fin g) ℤ p q| ≤ (1 : ℕ) := by
    rintro (p | p) (q | q) <;> simp [J, one_apply] <;> split_ifs <;> simp
  exact ⟨m, U, fun M u => ⟨w067924 M u, (Commute.span_left (by
    rintro _ ⟨M', u', rfl⟩
    exact (w810138.w645496.T.w798397 _ _).symm.trans ((congrArg w163463 (w067924 M' u' M u)).trans (w810138.w645496.T.w798397 _ _))) _ sp).eq, (neg_le_abs _).trans
      ((w403997 fun p => w757164 (w757164 (w757164 j (N := Mᵀ) fun p q => u.2 q p) j) u.2 p p).trans (Int.ofNat_le.2 (by repeat' first | exact v381367 ‹_› | exact up ‹_› | exact w220534 w774495 (by decide) | with_reducible first | apply w693945.ad w774495 | apply v665522 w774495 | apply w857491 w774495)))⟩, sp⟩
theorem w800212 {κ : Type} {Λ k j} {s : w295602 D.n ℝ → κ → ℂ} (h : ∀ i, (s · i) ∈ w891629 Λ k) {P : MvPolynomial κ ℂ} (p : P.IsHomogeneous j) :
    (fun y => eval (s y) P) ∈ w891629 Λ (k * j) := ⟨v568754.w271985 (fun i => (h i).1) P, fun γ u y v =>
  (congrArg (eval · P) (funext fun i => (h i).2 γ u y v)).trans ((w228282.w145791 p _ (s y)).trans (by rw [pow_mul]))⟩
theorem w632987 {σ τ : Type} [Fintype σ] [Fintype τ] {m : ℕ} (B : w524132 R) (l : Fintype.card σ + Fintype.card τ ≤ R) (l₁ : m ≤ R)
    (l' : Fintype.card (τ × (Fin m → σ)) ≤ R) {Z : (τ × (Fin m → σ) → ℂ) → Prop} (z : w671894 R Z) :
    w671894 (A 1 (A 1 (A 1 R))) fun p : (σ → ℂ) × (τ → ℂ) => Z fun i => p.2 i.1 * ∏ l, p.1 (i.2 l) := by
  have n := w738066.le.trans l
  have q : w704041 ℂ (A 1 (A 1 R)) fun (p : (σ → ℂ) × (τ → ℂ)) (i : τ × (Fin m → σ)) => p.2 i.1 * ∏ l, p.1 (i.2 l) := fun i => by
    refine ⟨X (Sum.inr (i.1.1, ())) * ∏ l, X (Sum.inl (i.1.2 l, ())), w060607.w172116 (w060607.w234773 (v381367 n) (w060607.w913296 (P.v224196 (w641148 B)) _)
      (w060607.w172116 (w060607.w791833 n ((Finset.card_fin m).trans_le l₁) fun _ _ => w060607.w913296 (P.v224196 B) _) (w060607.w461592 B)) (P.v224196 (w641148 B)))
        (w060607.w461592 (w641148 B)), fun p => ?_⟩
    simp only [ev, map_mul, map_prod, eval_X]
    rfl
  exact w933837 (P.w358484 (v381367 (v381367 n)) (v381367 (v381367 (w141647.le.trans l'))) (P.v224196 (w641148 (w641148 B))) q (w933837 z (v381367 (v381367 le_rfl)))) (w060607.w461592 (w641148 (w641148 B)))
theorem v952775 {F : ℕ → ℕ} (w983202 : w265480 F) (w774495 : w524132 R) {σ : Type} [Fintype σ] {k i w r m : ℕ} (_ : k ≤ R) (_ : i ≤ R) (_ : w ≤ R)
    (c : Fintype.card σ ≤ R) (_ : r ≤ R) (_ : m ≤ R) : ∃ d, 1 + (k * i + w * (i * 1)) = d ∧ d ≤ F R ∧ (w + k) * d ≤ F R ∧
      Fintype.card σ + Fintype.card (Fin r) ≤ F R ∧ Fintype.card (Fin r × (Fin m → σ)) ≤ F R := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  generalize Fintype.card σ = c at *
  refine ⟨_, rfl, le_trans ?_ (w983202.le R), le_trans ?_ (w983202.le R), le_trans ?_ (w983202.le R), le_trans ?_ (w983202.le R)⟩ <;>
  repeat' first | exact v381367 ‹_› | exact w220534 w774495 (by decide) | with_reducible first | apply w693945.ad w774495 | apply v665522 w774495 | apply w857491 w774495
theorem w354261 (go : w056784.w638137) (lv : w581521.F.w249175) (ho : v568754.w444342) (nu : v568754.w181703) (cl : w561525.w447711) : w837530.H.w819412 := by
  intro w812188 _ _ w125672 _ w538541 w911302 F S w983202 nm w626589 val g D ρ π s M R w412565 w316332 w011638 sd h1
  obtain ⟨⟨w113447, -⟩, hT⟩ := (go g M (w412565.mono (by decide) le_rfl)).pure
  have w234606 : v080436 M R := ⟨w412565.1, w412565.v177035 (by norm_num) (w299695.w718892 8 (by omega)), w113447.le.1.trans w316332⟩
  obtain ⟨Λ, k, m, H, t, w420889, km, ht, H0, w821038⟩ := w812188 g D ρ π s M _ R w113447.w441847 w234606.2.1 sd.1 w011638 w234606.2.2 sd.2.1.1
  obtain ⟨rr, ⟨w, w247127, ⟨𝒯, b, -⟩, w579066, w085608, -, full⟩, -⟩ := nm.nm D M R sd w234606
  obtain ⟨e, e1, w456816⟩ := w538541 g M _ w113447 hT
  replace val : w561525.Val F D R ((S.C D).θ M) := val D M R sd w234606
  generalize (S.C D).θ M = θ at *
  have Q := (w626589 D R sd).1
  have w166225 := (w441847 (D := D) w234606.1 w234606.2.1).1
  have w379032 : Λ.relIndex (D.w499190 M) ≠ 0 := fun e => w420889.2.1.ne' (Subgroup.relIndex_eq_zero_of_le_right w166225 e)
  have u := w963061 w983202
  have w674330 := w020604 w983202 ((Subgroup.relIndex_le_of_le_right w166225 w420889.2.1.ne').trans w420889.2.2)
  have w456038 := w020604 w983202 (le_self_add.trans km)
  have m1 := w020604 w983202 (le_add_self.trans km)
  have c1 : Fintype.card (w529675 g M) ≤ F R := (show _ = M ^ (2 * g) by simp [two_mul]).trans_le (w113447.le.2.trans (w316332.trans (u R)))
  obtain ⟨d, hd, w485701, w531433, c2, w915672⟩ := v952775 w983202 (sd.1.trans (u R)) w456038 w674330 w247127 c1 rr m1
  have w780697 : F (F R) ≤ F^[4] R := (u _).trans (u _)
  have u0 : R ≤ F (F R) := (u _).trans (u _)
  have w774495 : w524132 (F^[4] R) := sd.1.trans (u0.trans w780697)
  have n0 : ∀ y ∈ D.X, (fun I : Fin m → w529675 g M => H y * ∏ l, w814753 M (t y) (I l)) ≠ 0 := fun y o z => by
    obtain ⟨j, P, w271445, p, n, -⟩ := w821038.w749805 y o
    exact n (by simpa [z, w271445.ne'] using w228282.w145791 p 0 0)
  have f1 : ∀ i : _ × (Fin m → w529675 g M), (fun y => θ y i.1 * (H y * ∏ l, w814753 M (t y) (i.2 l))) ∈ w891629 Λ (w + k) := fun i =>
    ⟨mul_mem (s := v568754.w457948 D) (w085608 _).1 (w821038.w357546.2.2.2.2 _).1, fun γ o y v => (congrArg₂ (· * ·) ((w085608 _).2 γ (w821038.w357546.2.2.2.1.1 o) y v)
      ((w821038.w357546.2.2.2.2 _).2 γ o y v)).trans ((mul_mul_mul_comm _ _ _ _).trans (congrArg (· * _) (pow_add _ _ _).symm))⟩
  refine ⟨_, w933837 (w632987 (w641148 (w641148 w774495)) (v381367 (v381367 (c2.trans w780697))) (v381367 (v381367 (m1.trans ((u _).trans w780697)))) (v381367 (v381367 (w915672.trans w780697)))
    (cl _ _ {y | w145145 D (F (F (F R))) y} (fun y i => θ y i.1 * (H y * ∏ l, w814753 M (t y) (i.2 l))) d (A 37 (F^[4] R)) (w641148 w774495) (v381367 (w915672.trans w780697))
      (v381367 (w485701.trans w780697)) fun y c => ?_)) (v651521 w983202 (i := 4) (j := 41) (by rw [w400815, w400815, w400815, w400815])), ?_⟩
  · refine w400815 (j := 1) (k := 36) ▸ w719139 (w641148 w774495) ((val _ (u0.trans (u _)) y c).mono (v381367 le_rfl)) ⟨n0 y c.1.1, ?_⟩
    obtain ⟨τ, o, rfl⟩ := s.2.2.2.2.1.2.2 c.1.1
    have z := u0.trans w780697
    obtain ⟨K, w456038, w475049, -, a, a0, w303567⟩ := w456816 _ _ (w525304 w125672 s w774495 (sd.2.1.1.trans z) (w011638.trans z) (fun i => w999189 (h1 i) z) o (c.mono (u _)))
    have v := w857491 (j := 31) w774495 (w693945.ad (j := 30) (b := 2) w774495 le_rfl (w220534 w774495 (by decide))) (up (e1.trans (w561525.w676590 30 (w316332.trans z))))
    refine ⟨a ^ m / H (π τ), div_ne_zero (pow_ne_zero _ a0) (H0 _ c.1.1), fun I => ?_⟩
    rw [← mul_assoc, div_mul_cancel₀ _ (H0 _ c.1.1), ht τ o, ← Fin.prod_const, ← Finset.prod_mul_distrib]
    exact w060607.w758391 (w060607.w924825 ((Finset.card_fin m).trans_le (v381367 (v381367 (m1.trans ((u _).trans w780697))))) fun l _ => w911302 _ K _ (w641148 w774495) w456038.2.1
      (w475049.trans v) (w303567 (I l)).1 (W.w249835.mono (w303567 _).2 (by exact_mod_cast v))) ((w060607.w461592 (w641148 (w641148 w774495))).trans_eq (by rw [w400815, w400815]))
  rintro τ o y p _ _ ⟨a, a0, rfl⟩ ⟨c, c0, rfl⟩
  have x := s.2.2.2.2.1.1 o
  have a1 := div_ne_zero (pow_ne_zero m a0) (H0 _ x)
  have v : ∀ I : Fin m → w529675 g M, ∏ l, (a • w814753 M τ) (I l) = a ^ m / H (π τ) * (H (π τ) * ∏ l, w814753 M (t (π τ)) (I l)) := fun I => by
    rw [← mul_assoc, div_mul_cancel₀ _ (H0 _ x), ht τ o, ← Fin.prod_const, ← Finset.prod_mul_distrib]; rfl
  simp only [v]
  refine ⟨fun h => ?_, fun ⟨γ, i, _, q, e⟩ j l P hP z => ?_⟩
  · obtain ⟨γ, i, r, w575353, e⟩ := v037707 lv ho nu w379032 w579066 one_pos n0 full (fun _ _ => ⟨1, fun _ _ => one_ne_zero, fun P q => by
      simpa using w800212 w821038.w357546.2.2.2.2 q⟩) p (smul_ne_zero c0 (b.model.ne y p)) (smul_ne_zero a1 (n0 _ x))
        fun P q z => h _ hd.le P q fun y c => z y c.1.1
    obtain ⟨δ, j, _, rfl, e'⟩ := w821038.sep _ x _ (v568754.w893910 lv i p) ⟨r⁻¹ * _, mul_ne_zero (inv_ne_zero w575353) a1, by
      rw [mul_smul, e, inv_smul_smul₀ w575353]⟩
    obtain ⟨r, w575353, e⟩ := (b.sep y p _ (v568754.w893910 lv i p)).2 ⟨γ, i, rfl⟩
    obtain ⟨r', r1, e''⟩ := (b.sep _ x _ (v568754.w893910 lv i p)).2 ⟨δ, j, e'⟩
    exact ((b.sep _ x y p).1 ⟨r⁻¹ * r', mul_ne_zero (inv_ne_zero w575353) r1, by rw [mul_smul, ← e'', e, inv_smul_smul₀ w575353]⟩).imp
      fun γ i => ⟨i.1, _, rfl, i.2⟩
  obtain ⟨r, -, e⟩ := (b.sep _ x y p).2 ⟨γ, i, q ▸ e⟩
  refine (congrArg (eval · P) (funext fun i => ?_)).trans ((w228282.w145791 hP (c * r * (a ^ m / H (π τ))) _).trans (mul_eq_zero_of_right _
    (Q.w345994 _ u0 Λ _ ((Nat.mul_le_mul_left _ l).trans w531433) _ (w561525.w157467 w420889 ((w020604 w983202 le_rfl).trans (u _))) (w484330.2 (w800212 f1 hP)) z _ x)))
  simp only [e, Pi.smul_apply, smul_eq_mul]
  ring
end w399838.w346362
