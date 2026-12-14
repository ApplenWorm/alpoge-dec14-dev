import P.M42387
import P.M87010

noncomputable section
namespace w439130.w208215.w937924
open Classical w439130.w469703 w439130.w057554 w439130.w208215 w439130.w208215.w700302 w439130.w208215.w476770 w439130.w208215.w714118

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F

theorem w715938 {u : Valuation F Γ} (hu : w877358 K u) {c : K} (hc : c ≠ 0) : u (ι c) = 1 :=
  w718088 ((Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hc)) one_ne_zero (by rw [hu.1, w094607])
    (by rw [hu.2, w291038])

theorem w733959 (S : v895175 2 K F D) {t : F} (ht : t ≠ 0) : w553964 (max 1 (S.w579066 t)) = max 0 (w553964 (S.w579066 t)) := by
  have w482155 : S.w579066 t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
  rcases le_total (S.w579066 t) 1 with h | h
  · rw [max_eq_left h, w094607, max_eq_left (w617052 w482155 h)]
  · have := w265044.w168669 one_ne_zero w482155 h
    rw [w094607] at this
    rw [max_eq_right h, max_eq_right this]

theorem w347789 (S : v895175 2 K F D) (t : F) : w875373 (max 1 (S.w579066 t)) = 0 := by
  rcases le_total (S.w579066 t) 1 with h | h
  · rw [max_eq_left h, w291038]
  · rw [max_eq_right h, S.w342915]

theorem w492102 (S : v895175 2 K F D) {g t : F} (k : ℕ) (hg : g ≠ 0) (ht : t ≠ 0) (h : v054334 S g t k ≤ 0) :
    S.w579066 g ≤ max 1 (S.w579066 t) ^ k := by
  have w902116 : S.w579066 g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have w988684 : max 1 (S.w579066 t) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  unfold v054334 at h
  have l : w553964 (S.w579066 g) ≤ w553964 (max 1 (S.w579066 t) ^ k) := by rw [w814998 w988684, w733959 S ht]; linarith
  refine (w159508 w902116 (pow_ne_zero _ w988684)).2 ?_
  rcases l.lt_or_eq with l | l
  · exact Or.inl l
  · exact Or.inr ⟨l, by rw [w650837 w988684, w347789, mul_zero, S.w342915]⟩

section w815824
variable [IsUltrametricDist K] [IsAlgClosed K] {base : Set F} {w982453 : (F → F) → Set F}
variable {a : Fin 4 → F} {la : K}

theorem w692176 {R : Subalgebra K F} {x : F} (hx : x ∈ R) (c : K) : x / ι c ∈ R := by
  rw [div_eq_mul_inv, ← map_inv₀]; exact R.mul_mem hx (R.algebraMap_mem _)

theorem w815824 (C : Complex 2 K F D base w982453) (core : Core C) (hN : ∀ x, v468383 K (C.S x).w579066)
    (hs : v232698 D a la) (h2 : ‖(2 : K)‖ = 1 / 2) {μ : ℝ} (hμ : v836415 (1 / 4) ≤ μ) {κ π : K}
    (hκ : ‖2 * κ‖ * μ ^ 2 < ‖π‖) (hπ : π ≠ 0) {w253539 w223984 : F} (hy0 : w253539 ∈ w176095 K (a 1) 3)
    (hy1 : w223984 ∈ w176095 K (a 1) 3) (h1 : (1 : F) ∈ base) (hab : ∀ i, a i ∈ base)
    (hpb : ∀ i j, w837989 D a la i j ∈ base) (hyb : w253539 ∈ base ∧ w223984 ∈ base)
    (hT : ∀ δ, a 1 ∈ w982453 δ ∧ (a 1)⁻¹ ∈ w982453 δ ∧ ι (8 * κ / π) ∈ w982453 δ ∧ (∀ i, a i ∈ w982453 δ) ∧
      (∀ i j, w837989 D a la i j ∈ w982453 δ) ∧ (ι κ * w263372.m768693 D δ a 3 / ι la - w253539) / ι π ∈ w982453 δ ∧
      (-(ι κ * w263372.m768693 D δ a 1) / (a 1 * ι la) - w223984) / ι π ∈ w982453 δ) :
    ∃ θ < 0, w265044.w889322 C (fun δ => (ι κ * w263372.m768693 D δ a 3 / ι la - w253539) / ι π) (a 1) 3 θ ∧
      w265044.w889322 C (fun δ => (-(ι κ * w263372.m768693 D δ a 1) / (a 1 * ι la) - w223984) / ι π) (a 1) 3 θ := by
  have n := hs.w333840.ne
  have w846707 := n 1
  have hla : ι la ≠ 0 := (map_ne_zero _).2 hs.ne
  have hpi : ι π ≠ 0 := (map_ne_zero _).2 hπ
  have hD : D (a 1) ≠ 0 := fun h => hs.w333840.w727026 1 3 (by decide) (by
    rw [v132842, hs.one, h, Derivation.map_one_eq_zero]; ring)
  have w925231 : ∀ z i, (C.S z).w579066 (a i) ≤ max 1 ((C.S z).w579066 (a 1)) := fun z i => by
    have := w708435 C core hN 1 (n i) hD h1 ⟨hab i, hab 1⟩
      (fun δ => ⟨(hT δ).2.2.2.1 i, (hT δ).1, (hT δ).2.1⟩) (w362906 hs i)
      (fun x hx => w617052 ((Valuation.ne_zero_iff _).2 (n i)) (w328683 (C.S x) hx hs i)) z
    simpa using w492102 (C.S z) 1 (n i) w846707 this
  have bp : ∀ z i j, (C.S z).w579066 (w837989 D a la i j) ≤ max 1 ((C.S z).w579066 (a 1)) ^ 2 := fun z i j => by
    by_cases hij : i = j
    · subst hij
      rw [show w837989 D a la i i = 0 by simp [w837989, v132842]]; rw [Valuation.map_zero]; exact zero_le'
    have p0 : w837989 D a la i j ≠ 0 := div_ne_zero (hs.w333840.w727026 j i (Ne.symm hij)) hla
    have := w708435 C core hN 2 p0 hD h1 ⟨hpb i j, hab 1⟩
      (fun δ => ⟨(hT δ).2.2.2.2.1 i j, (hT δ).1, (hT δ).2.1⟩) (w280975 hs i j)
      (fun x hx => w617052 ((Valuation.ne_zero_iff _).2 p0) (by
        have := (hs.le i j).2 _ hx 1 (by rw [norm_one]); rwa [map_one, Valuation.map_one] at this)) z
    exact w492102 (C.S z) 2 p0 w846707 this
  have w028177 : ∀ u : Valuation F Γ, w877358 K u → u (ι κ) ≤ 1 := fun u hu => by
    have := w176095.c (K := K) (t := a 1) κ u hu; rwa [pow_zero] at this
  have w486690 : ∀ δ, (fun δ => (ι κ * w263372.m768693 D δ a 3 / ι la - w253539) / ι π) δ ∈ w982453 δ ∧ a 1 ∈ w982453 δ ∧
      (a 1)⁻¹ ∈ w982453 δ := fun δ => ⟨(hT δ).2.2.2.2.2.1, (hT δ).1, (hT δ).2.1⟩
  have w235041 : ∀ δ, (fun δ => (-(ι κ * w263372.m768693 D δ a 1) / (a 1 * ι la) - w223984) / ι π) δ ∈ w982453 δ ∧ a 1 ∈ w982453 δ ∧
      (a 1)⁻¹ ∈ w982453 δ := fun δ => ⟨(hT δ).2.2.2.2.2.2, (hT δ).1, (hT δ).2.1⟩
  have w513455 : ∀ R : Subalgebra K F, (∀ x ∈ base, x ∈ R ∧ x⁻¹ ∈ R) → ∀ δ : F → F, (∀ x ∈ R, D x ∈ R ∧ δ x ∈ R) →
      (fun δ => (ι κ * w263372.m768693 D δ a 3 / ι la - w253539) / ι π) δ ∈ R := fun R hR δ w272845 => by
    have hm := w183991 R δ w272845 (fun i => hR _ (hab i)) 3
    exact w692176 (R.sub_mem (w692176 (R.mul_mem (R.algebraMap_mem κ) hm.1) la) (hR _ hyb.1).1) π
  have w340891 : ∀ R : Subalgebra K F, (∀ x ∈ base, x ∈ R ∧ x⁻¹ ∈ R) → ∀ δ : F → F, (∀ x ∈ R, D x ∈ R ∧ δ x ∈ R) →
      (fun δ => (-(ι κ * w263372.m768693 D δ a 1) / (a 1 * ι la) - w223984) / ι π) δ ∈ R := fun R hR δ w272845 => by
    have hm := w183991 R δ w272845 (fun i => hR _ (hab i)) 1
    show (-(ι κ * w263372.m768693 D δ a 1) / (a 1 * ι la) - w223984) / ι π ∈ R
    rw [show -(ι κ * w263372.m768693 D δ a 1) / (a 1 * ι la) = -(ι κ * w263372.m768693 D δ a 1) * (a 1)⁻¹ / ι la by ring]
    exact w692176 (R.sub_mem (w692176 (R.mul_mem (R.neg_mem (R.mul_mem (R.algebraMap_mem κ) hm.1))
      (hR _ (hab 1)).2) la) (hR _ hyb.2).1) π
  have w449578 : ∀ (δ : F → F) (u : Valuation F Γ), w877358 K u → (∀ x, u (δ x) ≤ u x) →
      u ((fun δ => (ι κ * w263372.m768693 D δ a 3 / ι la - w253539) / ι π) δ) ≤ max 1 (u (a 1)) ^ 3 := fun δ u hu hδ => by
    obtain ⟨w042049, -⟩ := w713740 hs δ u hu hδ
    show u ((ι κ * w263372.m768693 D δ a 3 / ι la - w253539) / ι π) ≤ _
    rw [map_div₀, w715938 hu hπ, div_one]
    refine (u.map_sub _ _).trans (max_le ?_ (hy0 u hu))
    rw [map_div₀, w715938 hu hs.ne, div_one, u.map_mul]
    calc u (ι κ) * u (w263372.m768693 D δ a 3) ≤ 1 * (u (ι la) * max 1 (u (a 1)) ^ 3) := mul_le_mul' (w028177 u hu) w042049
      _ = max 1 (u (a 1)) ^ 3 := by rw [w715938 hu hs.ne, one_mul, one_mul]
  have w040980 : ∀ (δ : F → F) (u : Valuation F Γ), w877358 K u → (∀ x, u (δ x) ≤ u x) →
      u ((fun δ => (-(ι κ * w263372.m768693 D δ a 1) / (a 1 * ι la) - w223984) / ι π) δ) ≤ max 1 (u (a 1)) ^ 3 := fun δ u hu hδ => by
    obtain ⟨-, p1⟩ := w713740 hs δ u hu hδ
    show u ((-(ι κ * w263372.m768693 D δ a 1) / (a 1 * ι la) - w223984) / ι π) ≤ _
    rw [show -(ι κ * w263372.m768693 D δ a 1) / (a 1 * ι la) = -(ι κ * (w263372.m768693 D δ a 1 / a 1)) / ι la by ring]
    rw [map_div₀, w715938 hu hπ, div_one]
    refine (u.map_sub _ _).trans (max_le ?_ (hy1 u hu))
    rw [map_div₀, w715938 hu hs.ne, div_one, Valuation.map_neg, u.map_mul]
    calc u (ι κ) * u (w263372.m768693 D δ a 1 / a 1) ≤ 1 * (u (ι la) * max 1 (u (a 1)) ^ 3) := mul_le_mul' (w028177 u hu) p1
      _ = max 1 (u (a 1)) ^ 3 := by rw [w715938 hu hs.ne, one_mul, one_mul]
  by_cases w336326 : κ = 0
  · subst w336326
    refine ⟨-1, by norm_num, ⟨w486690, w513455, w449578, fun z d => Or.inl ?_⟩, ⟨w235041, w340891, w040980, fun z d => Or.inl ?_⟩⟩
    · simp
    · simp
  have w376869 : (8 : K) ≠ 0 := by
    intro h; have := congrArg norm h
    rw [show (8 : K) = 2 * 2 * 2 by norm_num, norm_mul, norm_mul, h2, norm_zero] at this; norm_num at this
  have w321531 : (8 * κ / π : K) ≠ 0 := div_ne_zero (mul_ne_zero w376869 w336326) hπ
  have hcc : ∀ z, w553964 ((C.S z).w579066 (ι (8 * κ / π))) = w553964 ((C.S C.root).w579066 (ι (8 * κ / π))) := by
    intro z
    have key : ∀ y, Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) C.root y →
        w553964 ((C.S y).w579066 (ι (8 * κ / π))) = w553964 ((C.S C.root).w579066 (ι (8 * κ / π))) := by
      intro y hy
      induction hy with
      | refl => rfl
      | @tail y z _ hyz ih =>
        obtain ⟨d, d', he⟩ := hyz
        obtain ⟨-, len, -, hl⟩ := C.edge _ _ he
        have e := (hl _ ((hT _).2.2.1)).2.1
        simp only [] at e
        rw [(C.S y).const, Int.cast_zero, mul_zero, sub_zero, (C.S z).size, (C.S y).size] at e
        rw [e, ih]
    exact key z (C.conn z)
  set θ := w553964 ((C.S C.root).w579066 (ι (8 * κ / π))) with hθ
  have w345048 : ∀ z, (C.S z).w579066 (ι (8 * κ / π)) ≠ 0 := fun z => (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 w321531)
  have w010263 : θ < 0 := by
    have w285968 : (1 / 2 : ℝ) ≤ μ ^ 4 := by
      have := pow_le_pow_left₀ (w762997 _).le hμ 4
      rwa [w165078 _ 4 1 (by norm_num), pow_one] at this
    have w533896 : ‖(8 : K) * κ‖ = ‖2 * κ‖ / 4 := by
      rw [show (8 : K) * κ = 2 * 2 * (2 * κ) by ring, norm_mul, norm_mul, h2]; ring
    have lt : ‖(8 * κ / π : K)‖ < ‖(1 : K)‖ := by
      rw [norm_div, norm_one, div_lt_one (norm_pos_iff.2 hπ), w533896]
      have : (1 / 4 : ℝ) ≤ μ ^ 2 := by nlinarith [sq_nonneg μ]
      nlinarith [norm_nonneg (2 * κ)]
    have w247127 := w332155 (hN C.root) lt
    rw [map_one, Valuation.map_one] at w247127
    rcases (w617052 (w345048 _) w247127.le).lt_or_eq with h | h
    · exact h
    · exact absurd (w718088 (w345048 _) one_ne_zero (by rw [h, w094607]) (by rw [(C.S C.root).w342915, w291038])) w247127.ne
  have w791008 : (8 : F) ≠ 0 := by rw [← map_ofNat ι 8]; exact (map_ne_zero _).2 w376869
  have w067710 : ∀ (z : C.V) (x m : F), x = ι (8 * κ / π) * (m / ι (8 * la)) →
      (C.S z).w579066 m ≤ (C.S z).w579066 (ι (8 * la)) * max 1 ((C.S z).w579066 (a 1)) ^ 3 →
      (C.S z).w579066 x = 0 ∨ w553964 ((C.S z).w579066 x) ≤ θ + (3 : ℕ) * max 0 (w553964 ((C.S z).w579066 (a 1))) := by
    intro z x m hx hm
    by_cases x0 : x = 0
    · left; rw [x0, Valuation.map_zero]
    right
    have w492572 : max 1 ((C.S z).w579066 (a 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    have w743392 : (C.S z).w579066 (ι (8 * la)) ≠ 0 := (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 (mul_ne_zero w376869 hs.ne))
    have b : (C.S z).w579066 x ≤ (C.S z).w579066 (ι (8 * κ / π)) * max 1 ((C.S z).w579066 (a 1)) ^ 3 := by
      rw [hx, (C.S z).w579066.map_mul, map_div₀ (C.S z).w579066]
      refine mul_le_mul_right ?_ _
      rw [div_le_iff₀ (zero_lt_iff.2 w743392), mul_comm]; exact hm
    have := w265044.w168669 ((Valuation.ne_zero_iff _).2 x0) (mul_ne_zero (w345048 z) (pow_ne_zero _ w492572)) b
    rw [w309752 (w345048 z) (pow_ne_zero _ w492572), w814998 w492572, w733959 (C.S z) w846707, hcc z] at this
    exact this
  refine ⟨θ, w010263, ⟨w486690, w513455, w449578, fun z d => ?_⟩, ⟨w235041, w340891, w040980, fun z d => ?_⟩⟩
  · have w678970 := (w889668 (C.S z) hs _ (le_max_left _ _) (w925231 z) (bp z) d).1
    refine w067710 z _ _ ?_ w678970
    simp only [map_div₀, map_mul, map_ofNat]
    field_simp
    ring
  · have w678970 := (w889668 (C.S z) hs _ (le_max_left _ _) (w925231 z) (bp z) d).2
    have e := w067710 z (-((fun δ => (-(ι κ * w263372.m768693 D δ a 1) / (a 1 * ι la) - w223984) / ι π) ((C.S z).δ d) -
      (fun δ => (-(ι κ * w263372.m768693 D δ a 1) / (a 1 * ι la) - w223984) / ι π) (C.S z).δ0)) _ ?_ w678970
    · rw [Valuation.map_neg] at e; exact e
    · simp only [map_div₀, map_mul, map_ofNat]
      field_simp
      ring
end w815824

end w439130.w208215.w937924
