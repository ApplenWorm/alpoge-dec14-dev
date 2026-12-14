module
public import P.M31982
public import P.M80595
public import P.M07797
import all P.M07797

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open w439130.V.w618655
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {G : ℕ → ℕ} {hT : w177396} {s : w119141} {d b : ℕ} {Ω : Type} {ψ φ : Type}

private theorem w695717.w638249 (hG : w767388 G) {R : Type} [Field R] {ν : v100803 R} {c : w695717 s ψ φ}
    (hs : s.w841495 b) (hc : c.w841495 b) {q : R} (hq : ν.size q ≤ b) (w751579 : ν.size q⁻¹ ≤ b) (f : φ)
    (j : w852238 s.σ.g) : ν.size (c.v563462 q q⁻¹ f j) ≤ G^[5] b := by
  rcases j with j | (_ | _)
  · have w376869 : 8 * (8 * s.σ.g - 8) ≤ G^[4] b :=
      hG.v904578 (hG.v764192 (i := 1) (by norm_num)) (w462098 hG (i := 0) hs.model.w236986)
    have he : 8 * (8 * s.σ.g - 8) * c.ε f ≤ G^[4] b :=
      (Nat.mul_le_mul_left _ (c.w421817 f)).trans (by rw [mul_one]; exact w376869)
    have hA : c.A * c.ε f ≤ G^[4] b :=
      (Nat.mul_le_mul_left _ (c.w421817 f)).trans (by rw [mul_one]; exact hG.v558824 4 hc.w049599)
    simp only [w695717.v563462]
    exact ν.w634057 hG (ν.v049081 hG (hG.v558824 4 hq) he) (ν.v049081 hG (hG.v558824 4 w751579) hA)
  · exact ν.v827238 hG
  · exact ν.v207317 hG

private theorem w130153.w072968 (hG : w767388 G) {R : Type} [CommRing R] {ν : v100803 R} {κ : Type}
    {N i : ℕ} {t : w130153 κ N R} (ht : t.w841495 ν (G^[i] b)) {z : R} (hz : z ∈ t.v716576) :
    ν.size z ≤ G^[i + 2] b := by
  rcases hz with hz | hz
  · obtain ⟨c, ⟨k, l⟩, rfl⟩ := Set.mem_iUnion.1 hz
    exact ν.w940624 hG (ν.v185148.w940624 hG (ht.eqn c) l) k
  · obtain ⟨γ, k, rfl⟩ := Set.mem_iUnion.1 hz
    exact hG.up (ν.w940624 hG (ht.trace γ) k) (by omega)

theorem w433795.w993628.v022012 {la : s.σ.Γ → w566519 s.σ.g d} {X : w194980 s.σ.g d}
    {e : Fin (w738265 s.σ.g d) → X.K} {C : w433795 la X e} {c : w695717 s ψ φ} {lam : w962455 s.σ.g → ℝ}
    {B J : ℝ} (F : C.w993628 c lam B) (hB : 0 ≤ B) (w513829 : B ≤ J) :
    (w438057 X.F J).size (F.U : X.F) ≤ 1 ∧ (w438057 X.F J).size (F.q : X.F) ≤ 1 := by
  have w517688 : B ≤ ((1 : ℕ) : ℝ) * max 1 J := by rw [Nat.cast_one, one_mul]; exact w513829.trans (le_max_right _ _)
  exact ⟨w122874 ((F.w417486 hB).trans w517688), w122874 (F.w141350.trans w517688)⟩

theorem w433795.v005351.v022012 (hG : w767388 G) (hs : s.w841495 b) (hd : d ≤ b) {V : w084521 hT s d Ω}
    (hV : V.w841495 b) {c : w695717 s ψ φ} (hc : c.w841495 b) {o : Ω} {U q : ℕ} {t : w577912 s ψ φ (V.X o).F}
    (ht : (V.C o).v005351 c (V.f o) U q t) (hU : (w438057 (V.X o).F (V.J o)).size (U : (V.X o).F) ≤ b)
    (hq : (w438057 (V.X o).F (V.J o)).size (q : (V.X o).F) ≤ b) :
    t.classes.w841495 (w900740 _) (w126701^[7] G b) ∧
      (∀ f, ∀ z ∈ t.v135461 c (.inr f), (w438057 (V.X o).F (V.J o)).size z ≤ w126701^[7] G b) ∧
      ∀ f, (w438057 (V.X o).F (V.J o)).size (t.v490912 c f) ≤ w126701^[7] G b := by
  set ν := w438057 (V.X o).F (V.J o) with hν
  have hH : w767388 (w126701^[6] G) := hG.w812168 6
  have w751579 : ν.size (q : (V.X o).F)⁻¹ ≤ b := by rw [hν, w190876]; exact hq
  have w957859 : b ≤ (w126701^[6] G)^[5] b := hH.v558824 5 le_rfl
  have w434411 : ∀ f η, (t.classes.table f η).w841495 ν ((w126701^[6] G)^[6] b) := fun f η =>
    (w084521.w841495.v513519 hG (hs.mono w957859) (hd.trans w957859) (hV.mono w957859) o η
      (fun j => w695717.w638249 hH hs hc hq w751579 f j) (ht.canonical f η)).mono
      (hG.w970934 le_rfl le_rfl)
  have w740289 : ∀ f, ν.size (t.small c f) ≤ (w126701^[6] G)^[0] b := fun f => by
    rw [w577912.small]
    split_ifs
    · rw [ht.U_eq]; exact hU
    · rw [ht.w428177, hν, w190876]; exact hU
  have w305810 : ∀ f, ν.size (t.w363970 c f) ≤ (w126701^[6] G)^[0] b := fun f => by
    rw [w577912.w363970]
    split_ifs
    · rw [ht.w428177, hν, w190876]; exact hU
    · rw [ht.U_eq]; exact hU
  have w291124 : ∀ f, ν.size (t.base.w389306 ^ c.ε f) ≤ (w126701^[6] G)^[2] b := fun f => by
    rw [ht.w667577]
    exact ν.v049081 hH (hH.v558824 1 w751579) ((c.w421817 f).trans (hH.v207317 (i := 0)))
  have ha : ∀ k, ν.size ((V.C o).a k) ≤ (w126701^[6] G)^[0] b := fun k => hV.w290048.value o k
  have w998640 : ∀ f j k, ν.size (t.part f j k) ≤ (w126701^[6] G)^[3] b := fun f j k => by
    rw [ht.w033886, w852813]
    refine (w119515 _ _).trans (hH.v707039 ?_ ?_)
    · exact ν.v904578 hH (ν.v796781 hH (ha k) (ha j)) (ν.v049081 hH (w740289 f) (hc.raise f j k))
    · exact hH.up (ν.v049081 hH (w740289 f) (hc.lower f j k)) (by omega)
  refine ⟨⟨fun f j => w947602 _, fun f η => (w434411 f η).v838020.mono (hG.w219179 (by norm_num) le_rfl)⟩,
    fun f z hz => hG.w219179 (n := 8) (by norm_num) ?_, fun f => hG.w219179 (n := 8) (by norm_num) ?_⟩
  · rcases hz with rfl | ((((rfl | hz) | ⟨r, hr, rfl⟩) | ⟨⟨j, k⟩, rfl⟩) | ⟨⟨j, k⟩, rfl⟩)
    · exact hH.up (w740289 f) (by omega)
    · exact hH.up (w291124 f) (by omega)
    · obtain ⟨η, hz⟩ := Set.mem_iUnion.1 hz
      obtain ⟨-, hz⟩ := Set.mem_iUnion.1 hz
      exact w130153.w072968 hH (w434411 f η) hz
    · have hinv := eq_inv_of_mul_eq_one_right (ht.w379040.w380616.branch.inverse _ _ (c.ne_of_mem f r hr))
      have w573381 : ∀ k, ν.size (t.base.v080867 k) ≤ (w126701^[6] G)^[0] b := fun k => by
        rw [ht.w379040.value]; exact ha k
      rw [w201712.v455516, hinv]
      refine hH.up (ν.v904578 hH (ν.v796781 hH (w573381 _) (w573381 _)) ?_) (by omega)
      rw [hν, w190876]
      exact ν.v796781 hH (w573381 _) (w573381 _)
    · exact hH.up (w998640 f j k) (by omega)
    · show ν.size (t.w633405 f j k) ≤ _
      rw [ht.w630715]
      exact hH.up ((w119515 _ _).trans (hH.v707039 (hH.up (w740289 f) (by omega)) (w998640 f j k)))
        (by omega)
  · rcases f with p | f
    · show ν.size t.base.w622650 ≤ _
      rw [ht.w428177, hν, w190876]
      exact hH.v558824 8 hU
    · exact hH.up (ν.v904578 hH (hH.up (w305810 f) (by omega)) (w291124 f)) (by omega)

end w439130.w250134
