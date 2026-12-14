import P.M45289
import P.M62866

noncomputable section

open MvPolynomial NumberField Module w341306 w341306.w618655

namespace w675311.E.w009958

variable {s N n d a b : ℕ} {K : Type} [Field K] [NumberField K] {F : w572068 s N K}

theorem w262274 {c c' : ℕ} {H H' : ℝ} (l : c ≤ c') (l' : H ≤ H') : w216535 c H F → w216535 c' H' F :=
  fun ⟨L, w674330, w399631, w514551, g, h1, h2⟩ => ⟨L, w674330, w399631, w514551, g, h1.trans l, fun α => w865756 l' (h2 α)⟩

omit [NumberField K] in
theorem w996675 [CharZero K] (o : v119115) (w648733 : w783066) (gi : w563437) (g : w371974 n d a b F) (φ : K →+* ℂ) {T e' : ℕ} (y : Fin T → K) (h : w837877 (w536605 y) (N - (n + 1)) e' F) :
    ∃ G : Fin (s + 1) → v288669 N ℂ, w258717 G = map φ F ∧ (∀ j, (G j).totalDegree ≤ d) ∧ (∀ k, v090508 n d a b k G) ∧ w837877 (w536605 (φ ∘ y)) (N - (n + 1)) e' (w258717 G) := by
  have g' := ((o.w149801 s N n d a b K F).2 ℂ φ).2 g
  obtain ⟨G, w659517, hG⟩ := o.w669462 s N n d a b ℂ _ g'
  have hom : ∀ j, (G j).IsHomogeneous d := fun j => ((hG _).1 (Submodule.subset_span ⟨j, rfl⟩)).2
  refine ⟨G, w659517.symm, fun j => (hom j).totalDegree_le, (gi s N n d a b G hom).1 (w659517 ▸ g'), ?_⟩
  have := (w648733 s N _ d e' K ℂ φ F g.w248965).1 _ h
  rwa [w536605, Set.image_insert_eq, map_zero, ← Set.range_comp, w659517] at this

theorem w042391 (o : v119115) (e : w990209) (w648733 : w783066) : w563437 → w063965 → w123246 → w181619 → w429736 w093909 → w229169 := by
  rintro gi ⟨c1, h1, H1⟩ ⟨cm, hm, w954675⟩ ⟨E, pE, w915672, h3, w478572⟩ fd
  obtain ⟨c2, h2, H2⟩ := fd (fun _ k => E k) (pE.to_comp.comp Computable.snd).to₂
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((e.w382273 _ _).2 a b).1
  have mu : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ * g σ := fun a b => ((e.w382273 _ _).2 a b).2.1
  have i0 : Computable fun σ : ℕ => σ := Computable.id
  have cs : ∀ n : ℕ, Computable fun _ : ℕ => n := fun n => Computable.const n
  have w144888 : Computable fun σ => σ + c2 (σ + c1 σ + c1 σ) := ad i0 (h2.comp (ad (ad i0 h1) h1))
  have w333408 : Computable fun u => cm u * (1 + 1) + ((w915672 u + 1) * (1 + 1) + (u.factorial + 0 + 1) + 1) + 1 :=
    ad (ad (mu hm (cs _)) (ad (ad (mu (ad h3 (cs 1)) (cs _)) (ad (ad ((e.w382273 _ _).2 i0 i0).2.2.2 (cs 0)) (cs 1))) (cs 1))) (cs 1)
  refine ⟨_, w333408.comp w144888, fun σ s N n d a b K _ _ F sz a0 g w277002 M M0 w113447 => ?_⟩
  obtain ⟨H, H0, hH⟩ := w641148 o.w988942 F
  obtain ⟨e', le, y, gc, hy⟩ := H1 σ s N n d a b K F sz a0 g M H M0 H0 hH w113447
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨G, w659517, w327731, ap, gc'⟩ := w996675 o w648733 gi g φ y gc
  obtain ⟨k, w044747, P⟩ := H2 (σ + c1 σ + c1 σ) ⟨s, N, n, d, a, b, e', c1 σ, G, φ ∘ y, 0⟩ ⟨by dsimp only; omega, fun j => (w327731 j).trans (by omega)⟩
  obtain ⟨p, w794211, τ', w249014, mv⟩ := P ⟨a0, w277002⟩ (fun k _ => ap k) gc'
  obtain ⟨τ, rfl, w943545⟩ := ((e.transfer _ K ℂ φ (E k) k p y).2 τ').1 w249014
  obtain ⟨u, hu⟩ : ∃ u, u = σ + c2 (σ + c1 σ + c1 σ) := ⟨_, rfl⟩
  have ht := w478572 u k p _ _ K y τ (by omega) w794211 (Nat.mul_pos M0 d.factorial_pos) w943545 fun O h i => (hy i).2 O h
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have w778853 : (1 : ℝ) ≤ M * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 M0) D1
  simp only [← hu]
  exact w262274 (Nat.mul_le_mul_right _ (by omega)) ((e.w848280 (cm u) _ _ _ 1 _ 1 r1 w778853).2.2.2.2.2.2.1 (one_mul _).ge).1
    (w954675 u s N n d a b K F (by omega) a0 g k _ p φ y τ _ (by omega) (by omega) (w778853.trans (e.w848280 _ 0 _ 0 0 _ 1 r1 w778853).1) (w659517 ▸ mv) fun i =>
      w865756 ((Real.exp_le_exp.2 (ht i)).trans (up e.w848280 (w915672 u) r1 M0 D1 (u := u) (by omega))) (o.w988942 K _).1)

theorem w023496 (o : v119115) (e : w990209) (w648733 : w783066) : w552825 → w563437 → w063965 → w123246 → w140877 → w593330 → w429736 w726573 → w759848 := by
  rintro w097175 gi ⟨c1, h1, H1⟩ ⟨cm, hm, w954675⟩ tt ⟨E, pE, w915672, h3, w478572⟩ fd J w513829
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((e.w382273 _ _).2 a b).1
  have mu : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ * g σ := fun a b => ((e.w382273 _ _).2 a b).2.1
  have w857491 : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ ^ g σ := fun a b => ((e.w382273 _ _).2 a b).2.2.1
  have i0 : Computable fun σ : ℕ => σ := Computable.id
  have cs : ∀ n : ℕ, Computable fun _ : ℕ => n := fun n => Computable.const n
  have w929975 : Computable fun u => u * (3 * (u * (2 * u) ^ u)) := mu i0 (mu (cs 3) (mu i0 (w857491 (mu (cs 2) i0) i0)))
  obtain ⟨s2, w895170, e2⟩ : ∃ s2 : ℕ → ℕ, Computable s2 ∧ ∀ u, s2 u = u + u * (3 * (u * (2 * u) ^ u)) * J (cm u + u) * (2 * u) ^ cm u + u * (3 * (u * (2 * u) ^ u)) :=
    ⟨_, ad (ad i0 (mu (mu w929975 (w513829.comp (ad hm i0))) (w857491 (mu (cs 2) i0) hm))) w929975, fun _ => rfl⟩
  obtain ⟨c2, h2, H2⟩ := fd (fun s k => E (s2 (s + k))) ((pE.comp w895170).comp Primrec.nat_add.to_comp).to₂
  obtain ⟨W, w333408, w487940, w271016⟩ := w097175 (fun u => cm u * (1 + 1) + ((w915672 (s2 u) + 1 + 1) * (1 + 1) + (u.factorial + 0 + 1) + 1) + 1 + u)
    (ad (ad (ad (mu hm (cs _)) (ad (ad (mu (ad (ad (h3.comp w895170) (cs 1)) (cs 1)) (cs _)) (ad (ad ((e.w382273 _ _).2 i0 i0).2.2.2 (cs 0)) (cs 1))) (cs 1))) (cs 1)) i0)
  have w930027 : Computable fun σ => σ + c1 σ + c1 σ := ad (ad i0 h1) h1
  refine ⟨fun σ => W (σ + c1 σ + c1 σ + c2 (σ + c1 σ + c1 σ)), w333408.comp (ad w930027 (h2.comp w930027)), fun σ s N n d a b K _ _ F sz a0 g w277002 w398963 M H M0 H0 w113447 hH => ?_⟩
  obtain ⟨e', le, y, gc, hy⟩ := H1 σ s N n d a b K F sz a0 g M H M0 H0 hH w113447
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨G, w659517, w327731, ap, gc'⟩ := w996675 o w648733 gi g φ y gc
  obtain ⟨k, w044747, P⟩ := H2 (σ + c1 σ + c1 σ) ⟨s, N, n, d, a, b, e', c1 σ, G, φ ∘ y, 0⟩ ⟨by dsimp only; omega, fun j => (w327731 j).trans (by omega)⟩
  obtain ⟨p, w794211, τ', w249014, mv⟩ := P ⟨a0, w277002⟩ (fun k _ => ap k) gc'
  obtain ⟨τ, rfl, w943545⟩ := (tt _ K ℂ φ _ k p y τ').1 w249014
  have lc := (w271016 _).trans (w487940 (Nat.add_le_add_left w044747 (σ + c1 σ + c1 σ)))
  obtain ⟨u, hu⟩ : ∃ u, u = σ + c1 σ + c1 σ + k := ⟨_, rfl⟩
  beta_reduce at w943545 lc ⊢
  rw [← hu] at w943545 lc
  generalize W (σ + c1 σ + c1 σ + c2 (σ + c1 σ + c1 σ)) = c at lc ⊢
  have ht := w478572 (s2 u) k _ p _ K y τ (by rw [e2]; omega) (Nat.mul_pos M0 d.factorial_pos) w943545 fun O h i => (hy i).2 O h
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have w778853 : (1 : ℝ) ≤ M * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 M0) D1
  refine ⟨cm u + u, by omega, by omega, fun H' w384590 hJ' => ?_⟩
  have w484899 : finrank ℚ K ≤ u := by omega
  have w144888 : c1 σ ≤ u := by omega
  have w419095 := fun i => w240261 o.w988942 (hy i).1
  have U := up e.w848280 (w915672 (s2 u) + 1) r1 M0 D1 (d := d) (u := u) (by omega)
  have w971503 := w778853.trans (e.w848280 ((w915672 (s2 u) + 1 + 1) * (1 + 1) + (u.factorial + 0 + 1) + 1) 0 _ 0 0 _ 1 r1 w778853).1
  have w643057 := ((e.w848280 (cm u) ((w915672 (s2 u) + 1 + 1) * (1 + 1) + (u.factorial + 0 + 1) + 1) _ _ 1 _ 1 r1 w778853).2.2.2.2.2.2.1 (one_mul _).ge).1.trans
    ((e.w848280 _ c _ _ 0 _ _ r1 w778853).2.2.1 (by omega) le_rfl le_rfl)
  refine w262274 (Nat.mul_le_mul_right _ (by omega)) ((v485831 r1 w384590).1.trans_le (mul_le_mul_of_nonneg_right w643057 (by positivity)))
    (w954675 u s N n d a b K F (by omega) a0 g k _ p φ y τ _ (by omega) (by omega) (one_le_mul_of_one_le_of_one_le w971503 (v485831 (B := 1) r1 w384590).2) (w659517 ▸ mv) fun i =>
      w865756 (fin r1 w484899 w144888 H0 w384590 D1 hJ' w419095 U ((ht i).trans_eq (by rw [← e2]))) (o.w988942 K _).1)

end w675311.E.w009958
