module
public import P.M90152
public import P.M20230
public import P.M96664

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.w711531
open w903466 w904492 v747052 w322504
variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w583466 {𝒰 𝒰' : Set (M.Sub Unit)} (h : Indep 𝒰 𝒰') {S T : M.Sub Unit} (hS : S ∈ 𝒰) (hT : T ∈ 𝒰') :
    w553964 (S ⊓ T) = w553964 S * w553964 T := by
  have e : S.w668941 T = (S ⊓ T).map (Matrix.of fun (_ : Unit × Unit) (_ : Unit) => (1 : K)) := by
    refine v747052.Sub.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨h1, h2⟩ := hx
      refine ⟨fun _ => x ((), ()), ⟨v747052.Sub.v089462.1 h1 (), ?_⟩, funext fun _ => by simp [w830422]⟩
      simpa [v089970, Fintype.sum_prod_type] using v747052.Sub.v089462.1 (v747052.Sub.v205885.1 h2) ()
    · obtain ⟨y, ⟨h1, h2⟩, rfl⟩ := hx
      exact ⟨v747052.Sub.v089462.2 fun _ => by simpa [w830422] using h1,
        v747052.Sub.v205885.2 (v747052.Sub.v089462.2 fun _ => by simpa [v089970, Fintype.sum_prod_type] using h2)⟩
  rw [← h S T (.gen hS) (.gen hT), e, w395118]
  intro x hx
  funext u
  simpa [w830422] using congrFun hx ((), ())

theorem w211319 (U : M.Sub Unit) : w327685 (w560912.v777704 U : M.F) 1 := by
  refine ⟨fun a => ?_, by norm_num [w560912.w340612], by norm_num [w560912.w340612]⟩
  have key (n : ℤ) : ((⌈a⌉ : ℤ) : ℝ) ≤ n ↔ a ≤ n := by exact_mod_cast Int.ceil_le
  simp only [w560912.w340612, Int.cast_nonpos, Int.ceil_le, Int.cast_zero, by simpa using key 1]

theorem w497949 (v : OnePoint K) : ∃ c : K, c ≠ 0 ∧ ∀ y : Fin 2 → M.W,
    v089970 M.W (w781849 (v749107 v) 2) (v089970 M.W (w741098 (w004295 v) 2) y) = fun _ => c • y 0 := by
  induction v using OnePoint.rec <;> [refine ⟨-1, by simp, ?_⟩; refine ⟨1, one_ne_zero, ?_⟩] <;>
    exact fun y => funext fun _ => by
      simp [w830422, w781849, w741098, w881701, w004295, v749107, Fin.sum_univ_two, Polynomial.coeff_X,
        Polynomial.coeff_one]

theorem w693110 {X : M.Sub (Fin 2)} {U : M.Sub Unit} {v : OnePoint K} (h : X.map (w781849 (v749107 v) 2) ≤ U) :
    X ≤ (w264436 fun j : Fin 2 => (w560912.v777704 U).step ((1 : ℕ) - j)).map (w741098 (w004295 v) 2) := by
  obtain ⟨c, hc, w000881⟩ := w497949 (M := M) v
  have hs : w741098 (w004295 v) 2 * (w741098 (w004295 v) 2)⁻¹ = 1 := by
    refine Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 ?_)
    induction v using OnePoint.rec <;> simp [Matrix.det_fin_two, w741098, w881701, w004295,
        Polynomial.coeff_one]
  calc X = (X.map (w741098 (w004295 v) 2)⁻¹).map (w741098 (w004295 v) 2) := by
        rw [v747052.Sub.v708928, hs, v747052.Sub.v117787]
    _ ≤ _ := v747052.Sub.v146988 _ (le_iInf fun j => ?_)
  refine v747052.Sub.w122697.1 ?_
  fin_cases j
  · intro y hy
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hy
    have key : v089970 M.W (w741098 (w004295 v) 2)⁻¹ x 0 = c⁻¹ • v089970 M.W (w781849 (v749107 v) 2) x () := by
      have e := congrFun (w000881 (v089970 M.W (w741098 (w004295 v) 2)⁻¹ x)) ()
      rw [w240270 (w741098 (w004295 v) 2), hs, v834731] at e
      rw [e, smul_smul, inv_mul_cancel₀ hc, one_smul]
    convert U.1.smul_mem c⁻¹ (h ⟨x, hx, rfl⟩) using 1
    · norm_num [w560912.w340612]
    · funext u
      simpa [v089970, Fin.sum_univ_two] using key
  · simp [w560912.w340612]

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Infinite K] [PerfectRing K p]

theorem w503504 (N : Finset (OnePoint K)) (Λ : OnePoint K → M.Sub Unit) {X : M.Sub (Fin 2)}
    (h : ∀ v ∈ N, X.map (w781849 (v749107 v) 2) ≤ Λ v) (s : OnePoint K) :
    X.map (w781849 (v749107 s) 2) ≤ (w926984 p N (fun v => w560912.v777704 (Λ v)) s).step (N.card - 1) := by
  let D : v999155 M N.card :=
    { g := fun i => w004295 (N.equivFin.symm i).1
      det := fun i => by induction (N.equivFin.symm i).1 using OnePoint.rec <;> simp [w004295,
          Matrix.det_fin_two_of]
      w560302 := w404921 N
      z := fun i => w560912.v777704 (Λ (N.equivFin.symm i).1)
      R := fun _ => 1
      int := fun _ => w211319 _ }
  have hN : ∀ v, v ∈ N ↔ v ∈ Set.range fun i => (N.equivFin.symm i).1 := fun v =>
    ⟨fun w573381 => ⟨N.equivFin ⟨v, w573381⟩, by simp⟩, fun ⟨i, e⟩ => e ▸ (N.equivFin.symm i).2⟩
  have hg : ∀ i, D.v957874 i (v749107 (N.equivFin.symm i).1) = 0 := fun i => by
    simp only [v999155.v957874, D]
    induction (N.equivFin.symm i).1 using OnePoint.rec <;> simp [w004295, v749107]
  have hidx : D.v498322 (N.card - 1) = 2 := by
    simp [v999155.v498322, v999155.w492462, D]
  have hs : v749107 s ≠ 0 := by induction s using OnePoint.rec <;> simp [v749107, Prod.ext_iff]
  rw [w986345 p N _ s D _ hN hg (fun _ => rfl), v999155.w567093, hidx, v999155.w515711 D 2 hs]
  exact v747052.Sub.v146988 _ (le_trans (le_iInf fun i => w693110 (h _ (N.equivFin.symm i).2)) (D.w194391 le_rfl))

omit [Infinite K] [PerfectRing K p] [CharP K p] [Fact p.Prime]

def w719275 (M : w322504.{0} K) : (w284285 M).Sub (Fin 2) :=
  (flat (M := M.tov747052)).symm (Sub.v345744 (fun q : Fin 2 × Fin 2 => if q.1 = q.2 then 1 else 0) ⊤)

def v532100 (M : w322504.{0} K) (s : OnePoint K) : (w284285 M).Sub Unit := (w719275 M).map (w781849 (v749107 s) 2)

def v821038 (s : OnePoint K) : Fin 2 → K := ![(v749107 s).2, (v749107 s).1]

private theorem w607481 (s : OnePoint K) : flat (v532100 M s : (M.tov747052.v440608 (Fin 2)).Sub Unit) =
    (⊤ : M.Sub Unit).v345744 fun q : Unit × Fin 2 => v821038 s q.2 := by
  refine (v747052.w933898 (M := M.tov747052) (w781849 (v749107 s) 2) (w719275 M)).trans ?_
  rw [w719275, flat.apply_symm_apply, v747052.Sub.w818639]
  congr 1
  funext ⟨u, k⟩
  fin_cases k <;> simp [Matrix.mulVec, dotProduct, w869914, w781849, v821038, Fintype.sum_prod_type]

theorem w843598 {s : OnePoint K} {x : Unit → Fin 2 → M.W} :
    x ∈ (v532100 M s).1 ↔ ∃ w : M.W, x = fun _ k => v821038 s k • w := by
  show (fun p : Unit × Fin 2 => x p.1 p.2) ∈ (flat (v532100 M s : (M.tov747052.v440608 (Fin 2)).Sub Unit)).1 ↔ _
  rw [w607481, v747052.Sub.w972515]
  simp [funext_iff]

theorem w138773 {s s' : OnePoint K} (h : s ≠ s') : v821038 s 0 * v821038 s' 1 - v821038 s 1 * v821038 s' 0 ≠ 0 := by
  induction s using OnePoint.rec <;> induction s' using OnePoint.rec <;> simp_all [v821038, v749107,
      sub_eq_zero, eq_comm]

theorem w097359 {s s' : OnePoint K} (h : s ≠ s') : v532100 M s ⊓ v532100 M s' = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨w, rfl⟩ := w843598.1 hx.1
  obtain ⟨w', hw'⟩ := w843598.1 hx.2
  have e0 := congrFun (congrFun hw' ()) 0
  have e1 := congrFun (congrFun hw' ()) 1
  have hw : (v821038 s 0 * v821038 s' 1 - v821038 s 1 * v821038 s' 0) • w = 0 := by
    rw [sub_smul, mul_smul, mul_smul, smul_comm (v821038 s 0), smul_comm (v821038 s 1), e0, e1,
      smul_comm (v821038 s' 1), sub_self]
  rw [smul_eq_zero_iff_right (w138773 h)] at hw
  exact v747052.Sub.v860310.2 (by simp [hw]; rfl)

theorem w289895 (hM : M.v296260 = 1) (s : OnePoint K) : w553964 (v532100 M s) = 1 / 2 := by
  obtain ⟨k, hk⟩ : ∃ k, v821038 s k = 1 := by
    induction s using OnePoint.rec <;> simp [v821038, v749107, Fin.exists_fin_two]
  rw [show w553964 (M := w284285 M) (v532100 M s) = w553964 (M := M) (flat (v532100 M s : (M.tov747052.v440608 (Fin 2)).Sub Unit)) / 2
    from w909077 _, w607481, v747052.Sub.v345744, w395118, w322504.w038050, hM]
  · norm_num
  · intro x hx
    funext u
    simpa [w830422, hk] using congrFun hx ((), k)

theorem w624788 (hM : M.v296260 = 1) : (w284285 M).v296260 = 1 := by
  rw [w322504.v296260, show w553964 (M := w284285 M) (⊤ : (w284285 M).Sub Unit) =
    w553964 (M := M) (flat (⊤ : (M.tov747052.v440608 (Fin 2)).Sub Unit)) / 2 from w909077 _, OrderIso.map_top, w322504.w038050, hM]
  norm_num

theorem w179887 (f : Module.End K M.W) (s : OnePoint K) : (v532100 M s).v240138 (f.compLeft (Fin 2)) := by
  intro x hx
  obtain ⟨w, rfl⟩ := w843598.1 hx
  exact w843598.2 ⟨f w, funext fun _ => funext fun k => map_smul f (v821038 s k) w⟩
end w357961.w080701.w711531
