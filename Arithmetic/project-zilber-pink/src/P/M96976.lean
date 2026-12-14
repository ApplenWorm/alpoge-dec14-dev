import P.M16787
import P.M00536

set_option autoImplicit false
noncomputable section
namespace w581521.w882884.w915899
open Matrix w581521.w397618 w581521.w243304 w581521.L
open w933418 (v921748 w940399 Eqv w524132 w277309 v083616 v159054 v261831)
open w581521.v169275

open IsLocalRing in
theorem w123457 {F : ℕ → ℕ} (w779923 : w399838.w265480 F) (w207706 : w234091.w931733) (w292208 : w558234) (w915672 : w815129) (w389817 : w399838.M.w343389 F) : w399838.M.w375998 (w399838.w733626 F) := fun D 𝔱 ρ M R sd w398963 lv => by
  classical
  obtain ⟨E, E', t, i, -, -, w038366, dg⟩ := w748516 ρ
  have w191678 := dg _ _ ρ.w481399.2.2
  have am : ∀ {S : Subring ℂ}, v327689 S E → v327689 S E' → ∀ σ, ρ.a σ ∈ S := fun a a' σ => by
    have : ρ.a (t (t.symm (σ, 0))).1 ∈ _ := (w833227 i a a').1 (w191678 ▸ w555943 ρ.ω ▸ w446092 ρ.ω) _
    rwa [t.apply_symm_apply] at this
  have := w779923.v157470 sd.1
  obtain ⟨M0, w654583, w202300⟩ := id lv
  have nn : Fintype.card (Fin D.n) ≤ R := (Fintype.card_fin _).trans_le sd.2.1.1
  have w392112 : ∀ x y, w399838.w123946 R (E x y) := fun x y => w038366 x y ▸ w398963.2.2.1 _ (x, ())
  have w427734 := w779923.w543616 w392112 i nn
  have w537118 : ∀ σ, w399838.w123946 (F (F (F R))) (ρ.a σ) := fun σ => by
    have := w779923.w471523 (w779923.w471523 w427734 (E' := v083616 (w277309 ρ.ω)) (fun x y => (w399838.M.w718058 (w398963.2.2.2 x y)).up) (by omega)) (fun x y => (w392112 x y).up) (by omega)
      (by omega) (t.symm (σ, 0)) (t.symm (σ, 0))
    rwa [w555943, w191678, ← mul_assoc, ← mul_assoc, i, one_mul, mul_assoc, i, mul_one, diagonal_apply_eq, Function.comp, t.apply_symm_apply] at this
  intro p hp d V l σ
  obtain ⟨v, rfl⟩ : ∃ v : v921748 p, v.V = V := ⟨⟨V, l⟩, rfl⟩
  have mv : ∀ {b z}, w399838.w123946 b z → b < p → z ∈ v.V := fun h o => w399838.M.w152416 h p hp o _ l
  have w641148 : M < p := by omega
  have a : v327689 v.V.toSubring E := fun x y => mv (w392112 x y) (by omega)
  have a' : v327689 v.V.toSubring E' := fun x y => mv (w427734 x y) (by omega)
  have k := mv (w399838.w060607.w128281 (w779923.w433939 (w399838.M.w653954 w779923 sd) (by omega))) (by omega)
  have u := fun σ τ => mv (w399838.w060607.w128281 (w779923.w392811 (w537118 σ) (w537118 τ))) (by omega)
  have sp : ∀ j (A B : w427199 D.n ℂ), (∀ s ∈ w430843 '' (D.w499190 M : Set (w473129 D.n)), v327689 v.V.toSubring (A * v083616 s * B)) →
      v327689 v.V.toSubring (A * v083616 (ad D.L ℚ (Pi.single j 1)) * B) := fun j A B h x y => by
    obtain ⟨S, c, m, q⟩ := w389817 D M R sd lv w398963.1.2.1 j
    rw [q, show v083616 (∑ γ ∈ S, c γ • w430843 γ) = ∑ γ ∈ S, (c γ : ℂ) • v083616 (w430843 γ) from (map_sum (Rat.castHom ℂ).mapMatrix _ _).trans
      (Finset.sum_congr rfl fun γ _ => Matrix.ext fun _ _ => Rat.cast_mul _ _), Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply]
    refine sum_mem fun γ w => ?_
    rw [mul_smul_comm, smul_mul_assoc]
    exact (h _ ⟨γ, (m γ w).1, rfl⟩).smul (mv (w399838.M.w718058 (m γ w).2) (by omega)) x y
  have := Nat.le_of_dvd M0 w654583
  have nu : ∀ {x : ℂ}, x ≠ 0 → x⁻¹ ∈ v.V → ¬ v.V.valuation x < 1 := fun n m h => by simpa [n] using w942729 m h
  refine ⟨fun G _ μ Γ g r => ?_, fun _ d η η' δ co h e c ⟨⟨j, hk⟩, f, q, w⟩ => ?_⟩
  · have m768693 : ∀ g, μ g⁻¹ = (μ g)⁻¹ := fun g => (inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm
    refine ⟨fun β h => ⟨Set.mem_preimage.2 (m768693 β ▸ w887911 k h), fun γ m => ?_, by_contra fun n => w840257 k h fun j => sp j _ _ ?_⟩, ?_⟩
    · obtain ⟨γ', b, e⟩ := (g γ).1 m
      exact Set.mem_preimage.2 (by rw [map_mul, e]; exact w108332 w207706 w654583 b h)
    · rintro _ ⟨γ, m, rfl⟩
      obtain ⟨x, e⟩ := r γ m
      obtain ⟨γ', -, b⟩ := (g _).1 (by_contra fun o => n ⟨x, (g x).2 ⟨γ, m, e⟩, o⟩)
      rw [map_mul, map_mul, m768693, e] at b
      rw [← w728465, ← w728465]
      exact (congrArg (fun X => v327689 _ (v083616 X)) b).mpr (w446092 _)
    have := Fact.mk hp
    have := w532367 (v := v) hp
    let ι := ZMod.castHom (dvd_refl p) (ResidueField v.V)
    let a₀ := fun τ => (⟨_, am a a' τ⟩ : v.V)
    let E₀ : w427199 D.n v.V := of fun x y => ⟨_, a x y⟩
    let E₁ : w427199 D.n v.V := of fun x y => ⟨_, a' x y⟩
    have inj := Matrix.map_injective (m := Fin D.n) (n := Fin D.n) (f := v.V.subtype) Subtype.val_injective
    have i₀ : E₁ * E₀ = 1 := inj (Matrix.map_mul.trans (i.trans (Matrix.map_one _ rfl rfl).symm))
    have e₀ : ρ.ω.map Int.cast = E₀ * diagonal (fun j => a₀ (t j).1) * E₁ := inj (w191678.trans (by
      simp only [Matrix.map_mul, diagonal_map (map_zero _)]; rfl))
    have w451517 : ∀ (R : Type) [CommRing R], (w825663 D.L R).det = (w825663 D.L ℤ).det := fun R _ => (Int.cast_det _).symm
    obtain ⟨W, w247127, w187560, w850106⟩ := w504400 ι (ω := ρ.ω.map Int.cast) (E := E₀.map (residue _)) (E' := E₁.map (residue _))
      (a := fun j => residue _ (a₀ (t j).1)) (residue _ (a₀ σ)) (by rw [← Matrix.map_mul, i₀, Matrix.map_one _ (map_zero _) (map_one _)])
      (by rw [← diagonal_map (map_zero _), ← Matrix.map_mul, ← Matrix.map_mul, ← e₀]; ext; simp)
      ((Fintype.card_le_of_injective (fun j => (t j.1).2) fun x y e => by
        have s : ∀ x : {j // residue _ (a₀ (t j).1) = residue _ (a₀ σ)}, (t x.1).1 = σ := fun x => by_contra fun n =>
          nu (sub_ne_zero.2 (ρ.w481399.1.ne n)) (u _ _) ((w620971 (a₀ _ - a₀ σ)).1 (by rw [map_sub, x.2, sub_self]))
        exact Subtype.ext (t.injective (Prod.ext ((s x).trans (s y).symm) e))).trans_eq (Fintype.card_fin 3))
      (w661033 ρ _) (fun z => nu (w084195 D.mem) k (by
        obtain ⟨m, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ((w451517 _).symm.trans z)
        rw [w451517, e, Int.cast_mul, Int.cast_natCast]; exact w942729 (intCast_mem _ m) l))
    obtain ⟨ln, S, s1, s2⟩ := w915672 _ p _ W (by omega) w804354 w247127 w187560
    have p0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have w433707 : ∀ {B B' : w427199 D.n ℤ} {β β'}, w277309 B = (p : ℚ) • β → w277309 B' = (p : ℚ) • β' → w277309 (Bᵀ * w825663 D.L ℤ * B') = (p ^ 2 : ℚ) • (βᵀ * w825663 D.L ℚ * β') :=
      fun {B B' β β'} e e' => by
        rw [w418333, w418333, show w277309 Bᵀ = (w277309 B)ᵀ from rfl, e, e', transpose_smul, smul_mul_assoc, smul_mul_smul_comm, pow_two]; rfl
    let w688233 := fun β s => μ β ∈ ρ.H v.V p M σ ∧ ∃ B, w277309 B = (p : ℚ) • μ β ∧ w217210 (p ^ 2) (Bᵀ * w825663 D.L ℤ * B) 0 ∧
      ∃ u : w295602 D.n (ZMod p), u ≠ 0 ∧ B.map Int.cast = vecMulVec s u
    have A : ∀ β, μ β ∈ ρ.H v.V p M σ → ∃ s ∈ S, w688233 β s := fun β h => by
      obtain ⟨b, -, -, e, n⟩ := w984563.1 h
      obtain ⟨-, w747348, w583709, -, ⟨B, eB⟩, -⟩ := w991203.1 b
      have o : Bᵀ * w825663 D.L ℤ * B = (p : ℤ) ^ 2 • w825663 D.L ℤ := w096662 (by rw [w433707 eB eB, L.w954675.w825663 w583709.1 w747348, w693582]; push_cast; rfl)
      let x := fun j i => (B i j : ZMod p)
      have x0 : ∀ j j', x j ⬝ᵥ w825663 D.L (ZMod p) *ᵥ x j' = 0 := fun j j' => by
        simpa [mul_apply, mulVec, dotProduct, w825663, x, -zsmul_eq_mul] using congrArg (Int.cast : ℤ → ZMod p) (congrFun₂ ((mul_assoc Bᵀ _ B).symm.trans o :) j j')
      have w164545 : B.map Int.cast = (p : ℂ) • v083616 (μ β) := (w555943 B).symm.trans (eB ▸ Matrix.ext fun _ _ => by simp)
      have w482496 : ∀ j, x j ∈ W := fun j => w850106 _ (funext fun y => by
        have := (w620971 ((((ρ.ω * B) y j : ℤ) : v.V) - a₀ σ * ((B y j : ℤ) : v.V))).2 (Eq.trans_lt (congrArg _ (by
          have : (ρ.ω.map Int.cast * B.map Int.cast - ρ.a σ • B.map Int.cast : w427199 D.n ℂ) =
              (p : ℂ) • ((ρ.ω.map Int.cast - ρ.a σ • 1) * v083616 (μ β) : w427199 D.n ℂ) := by
            rw [← mul_smul_comm, ← w164545, sub_mul, smul_mul_assoc, one_mul]
          simpa [mul_apply, a₀] using congrFun₂ this y j)) (w942729 (e y j) l))
        simpa [mul_apply, mulVec, dotProduct, x, sub_eq_zero] using this)
      obtain ⟨j, x1⟩ : ∃ j, x j ≠ 0 := by_contra fun z => n fun y j => by
        obtain ⟨m, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (congrFun (not_not.1 (not_exists.1 z j)) y)
        rw [← mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero) (show (p : ℂ) * m = p * v083616 (μ β) y j by simpa [e] using congrFun₂ w164545 y j)]
        exact intCast_mem _ _
      obtain ⟨s, m, c, e⟩ := s2 _ (w482496 j) (x0 j j) x1
      choose c' e' using fun j' => ln _ (w482496 j) _ (w482496 j') x1 (x0 j j) (x0 j j') (x0 j' j')
      have z : ∀ j' y, x j' y = s y * (c' j' * c) := fun j' y => by rw [e' j', e]; simp only [Pi.smul_apply, smul_eq_mul]; ring
      exact ⟨s, m, h, B, eB, fun y y' => ⟨w825663 D.L ℤ y y', by simp [o, -zsmul_eq_mul]⟩, fun j => c' j * c,
        fun q => x1 (funext fun y => by rw [z, show c' j * c = 0 from congrFun q j, mul_zero]; rfl), Matrix.ext fun y j' => z j' y⟩
    have B : ∀ β β' s, w688233 β s → w688233 β' s → v327689 v.V.toSubring (v083616 ((μ β)⁻¹ * μ β')) := by
      rintro β β' s ⟨h, B, e, b⟩ ⟨-, B', e', b'⟩
      choose Z z using w292208 _ p _ B B' s hp (by omega) w804354 (by rintro _ (rfl | rfl); exacts [b, b'])
      have o : w277309 (of Z) = (μ β)ᵀ * w825663 D.L ℚ * μ β' := Matrix.ext fun x y => mul_left_cancel₀ (pow_ne_zero 2 p0) (by
        simpa using (congrArg (Int.cast : ℤ → ℚ) ((z x y).symm.trans (sub_zero _))).trans (congrFun₂ (w433707 e e') x y))
      refine w484959 k ?_
      have := w446092 (S := v.V.toSubring) (of Z)
      rwa [o, w728465, w728465, show v083616 (w825663 D.L ℚ) = w825663 D.L ℂ from Matrix.ext fun _ _ => Rat.cast_intCast _,
        show v083616 (μ β)ᵀ = (v083616 (μ β))ᵀ from rfl, ← w090977 h.1, mul_assoc, ← w728465] at this
    choose! y hy using fun s (h : ∃ β, w688233 β s) => h
    refine ⟨S.image y, Finset.card_image_le.trans s1, fun β h => ?_⟩
    obtain ⟨s, m, c⟩ := A β h
    have c' := hy s ⟨β, c⟩
    obtain ⟨γ, b, e⟩ := w728312 hp (Nat.coprime_of_lt_prime M0.ne' w641148 hp).symm (j := 1) (j' := 1) ((pow_one p).symm ▸ c'.1.1)
      ((pow_one p).symm ▸ h.1) (w104452 c'.1.2.1 (w136838 h.2.1)) (B _ _ s c' c) (B _ _ s c c')
    exact ⟨_, Finset.mem_image_of_mem y m, (g _).2 ⟨γ, b, by rw [map_mul, m768693, e, ← mul_assoc, w840396 c'.1.1, one_mul]⟩⟩
  obtain rfl := inv_eq_right_inv e
  choose x hx using w509195.w257273 ρ.wt (w320326 hk) fun τ => (Submodule.span_le (p := LinearMap.eqLocus (v083616 δ).mulVecLin .id)).2 (by
    rintro _ ⟨a, m, rfl⟩
    exact (w124005 δ _).symm.trans (congrArg v337716 ((w506176 δ a).trans (congrArg w729349 (f a m))))) (ρ.tor τ)
  have w333905 := dg _ _ hx
  have w944199 : ∀ j, v.V.valuation (x j) = v.V.valuation p ^ (if σ = j.1 then 1 - (j.2.1 : ℤ) else 0) := fun j =>
    w _ _ _ (ρ.e.ne_zero j) ((ρ.wt σ j).trans (by split_ifs <;> simp)) (hx j)
  obtain ⟨c1, c2, -⟩ := conj i (w := fun j => if σ = (t j).1 then 1 - ((t j).2.1 : ℤ) else 0) (fun j => by
    have := (t j).2.2
    split_ifs <;> omega) rfl hp a a' hk w333905 fun j => w944199 _
  obtain ⟨-, h1, h2, h3, -⟩ := w991203.1 hk
  have q' := w300222 (show Eqv p (M * d * d) δ 1 by rwa [mul_assoc, ← pow_two]) (w991203.1 h).2.2.2.2.1.choose_spec (w991203.1 h).2.2.2.2.2.choose_spec
  rw [mul_one, e] at q'
  have r := (w717904 (v := v) hp co h).le w454151
  have r' := (w717904 (v := v) hp co (w991288 h)).le w454151
  refine w984563.2 ⟨w597554 hp v co h (w991288 h) (w991203.2 ⟨hp.pos, h1, h2, h3, w048594 hp hk c1, w048594 hp (w991288 hk) c2⟩) (w086039.symm ▸ q'), q',
    (c.mul_left ?_).mul_left (w223749 h c), ?_, fun m => ?_⟩
  · refine Matrix.map_injective (f := (Rat.cast : ℚ → ℂ)) Rat.cast_injective ((w728465 ..).trans (Eq.trans ?_ (w728465 ..).symm))
    exact w509195.w231635 ρ.e fun j => by simp only [w555943, ← mulVec_mulVec, ρ.w481399.2.2, hx, mulVec_smul, smul_smul, mul_comm]
  · rw [w728465, w728465, ← mul_assoc, ← mul_assoc, w287521 c, mul_assoc (v083616 η), dg (_ * v083616 δ) (fun j => x j * (ρ.a j.1 - ρ.a σ)) fun j => by
      simp only [← mulVec_mulVec, hx, mulVec_smul, sub_mulVec, ρ.w481399.2.2, smul_mulVec, one_mulVec, ← sub_smul, smul_smul]]
    refine (r.mul ((w833227 i a a').2 fun j => ?_)).mul r'
    by_cases o : σ = (t j).1
    · simp [o]
    · exact mul_mem (w586507 (by simp [w944199, o])) (sub_mem (am a a' _) (am a a' _))
  · have := (r'.mul m).mul r
    rw [← w728465, ← w728465, mul_assoc, mul_assoc, w840396 h, mul_one, ← mul_assoc, w840396 h, one_mul, w333905, w833227 i a a'] at this
    refine nu (Nat.cast_ne_zero.2 hp.ne_zero) (w586507 ?_) l
    simpa [w944199] using w389279 (this (t.symm (σ, 2)))

end w581521.w882884.w915899
