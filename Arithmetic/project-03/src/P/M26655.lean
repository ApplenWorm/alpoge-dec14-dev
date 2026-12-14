module
public import P.M85505
public import P.M07867

@[expose] public section

noncomputable section
namespace w439130.w364882
open MvPolynomial w439130.V.w618655 w006047

attribute [local instance] v827334.w837835 v827334.w879680

theorem w135305 : w440289 := by
  intro w209814 hCS G G' w513829 hS w601432 w538962 E g ι _ w hw
  have hG : w767388 G := w513829.1
  have hA : v074912.w353828 G := hS.1.1
  have hR : v074912.v801307 G := hS.1.2.1
  have hQ : v074912.Quot G := hS.1.2.2.2.2.1
  obtain ⟨M⟩ := w601432 E g ι w hw
  have h1 : G g ≤ G^[1] g := le_rfl
  have w850987 : 1000 ≤ G^[2] g := hG.w397981 g
  have h2 : 2 * G g + 1 ≤ G^[3] g := by
    have := hG.v707039 (hG.v707039 h1 h1) (le_trans (by norm_num) w850987 : 1 ≤ G^[2] g)
    rw [two_mul]; exact this
  have w376869 : 8 * G g ^ 2 ≤ G^[3] g := by
    have hsq : G g ^ 2 ≤ G^[2] g := by rw [sq]; exact hG.v904578 h1 h1
    exact hG.v904578 (le_trans (by norm_num) w850987 : 8 ≤ G^[2] g) hsq
  have hdim : M.dim ≤ G^[6] g := M.size.1.trans (hG.up h1 (by norm_num))
  have w795580 : M.minimal.natDegree ≤ G^[6] g := M.size.2.2.2.2.2.1.1.trans (hG.up h1 (by norm_num))
  have hsize : G (2 * G g + 1) ≤ G^[6] g := hG.up (hG.v073861 h2) (by norm_num)
  have hdisc : ∀ k, v992012 (G^[k] (G^[6] g)) M.w739387 := fun k =>
    w814784 ((hG.up w376869 (by norm_num)).trans (hG.w016201 k _)) M.w245678
  have w221092 : map (algebraMap ℤ ℚ) M.w739387 ≠ 0 := fun h =>
    M.w154907 (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [h, map_zero]))
  have w424931 : ∀ k (O O' : Subalgebra (MvPolynomial (Fin M.dim) ℚ) (gen w)), M.w556663 (G^[k] (G^[6] g)) O →
      M.order ≤ O → (O' : Set (gen w)) = w036980 (w008211 O (map (algebraMap ℤ ℚ) M.w739387)) →
      M.w556663 (G^[k + 1] (G^[6] g)) O' := fun k O O' hP w474133 w494166 => by
    rw [Function.iterate_succ_apply']; exact M.w379203 G w538962 (hdisc k) hP w474133 w494166
  have hchain : ∃ j ≤ M.v084464.dim * (map (algebraMap ℤ ℚ) M.w739387).totalDegree,
      ∃ O : Subalgebra (MvPolynomial (Fin M.dim) ℚ) (gen w), M.w556663 (G^[j] (G^[6] g)) O ∧ M.order ≤ O ∧
        (Subalgebra.toSubmodule O).FG ∧ ∀ x : gen w, IsIntegral (MvPolynomial (Fin M.dim) ℚ) x → x ∈ O :=
    w010266 w209814 hCS G M.w556663 (G^[6] g) M.v084464.dim M.v084464.basis
      (map (algebraMap ℤ ℚ) M.w739387) M.order M.v598205 M.w965136 M.w550569 w221092
      (fun _ hx => M.w547734 hx) M.w985633 (M.w247704 G hR hdim w795580 hsize) w424931
  obtain ⟨j, hj, O, ⟨z, hz, w887369⟩, -, hfg, w264725⟩ := hchain
  have w061180 : j + 8 ≤ G^[99] g := by
    have w695990 : (map (algebraMap ℤ ℚ) M.w739387).totalDegree ≤ 8 * G g ^ 2 := M.w327123
    have hpd : M.v084464.dim ≤ G g := by rw [M.v125588]; exact M.size.2.2.2.2.2.1.1
    have hj' : j ≤ G g * (8 * G g ^ 2) := hj.trans (Nat.mul_le_mul hpd w695990)
    have w728137 : G g * (8 * G g ^ 2) ≤ G^[4] g := hG.v904578 (hG.up h1 (by norm_num)) w376869
    have w820765 : 8 ≤ G^[4] g := hG.up (le_trans (by norm_num) w850987 : 8 ≤ G^[2] g) (by norm_num)
    exact (hG.v707039 (hj'.trans w728137) w820765).trans (hG.w324033 (by norm_num) le_rfl)
  have w471838 : G^[j + 8] g ≤ G' g := by
    have := w513829.2 g
    rw [Function.iterate_one] at this
    exact (hG.w324033 w061180 le_rfl).trans this
  have w242643 : G^[j] (G^[6] g) = G^[j + 6] g := (Function.iterate_add_apply G j 6 g).symm
  have w633919 : G (G (G^[j] (G^[6] g))) = G^[j + 8] g := by
    rw [w242643, ← Function.iterate_succ_apply' G, ← Function.iterate_succ_apply' G]
  have w907690 : G^[j] (G^[6] g) ≤ G' g := by
    rw [w242643]; exact (hG.w324033 (by omega) le_rfl).trans w471838
  have w155656 : 0 < G^[j] (G^[6] g) :=
    lt_of_lt_of_le (Nat.zero_lt_of_lt (hG.v269580 g)) ((hG.up h1 (by norm_num)).trans (hG.w016201 j _))
  have w053551 : g ≤ G^[j] (G^[6] g) := (hG.w016201 6 g).trans (hG.w016201 j _)
  let w733844 : Fin (G' g) → E.K := fun i => (z ⟨i % G^[j] (G^[6] g), Nat.mod_lt _ w155656⟩ : E.K)
  have hmem : ∀ k, z k ∈ O := fun k => by
    have : z k ∈ Subalgebra.toSubmodule O := hz ▸ Submodule.subset_span ⟨k, rfl⟩
    exact this
  have w240261 : ∀ k, w854558 (G' g) E.y (z k : E.K) := fun k => by
    have w168374 : M.w551036.w889322 (G^[j] (G^[6] g)) w := ⟨w887369.1, hw.2.1.trans w053551, fun l => w077248
      ((hG.w907279 3 h2).trans ((hG.up le_rfl (by norm_num)).trans (hG.w016201 j _)))
      (M.w161162 G hA hG l)⟩
    have hq := hQ M.w551036 _ ι w (z k : E.K) w168374 (w887369.2.2 k) (z k).2
    have hr := (hR E (G (G^[j] (G^[6] g))) ι).1 w (z k : E.K)
      (fun l => w077248 (w053551.trans (hG.v269580 _).le) (hw.2.2 l)) hq
    rw [w633919] at hr
    exact w077248 w471838 hr
  refine ⟨w733844, ⟨hw.1.trans (w053551.trans w907690), (Fintype.card_fin _).le, fun i => w240261 _⟩, fun i => ⟨(z _).2, ?_⟩, ?_⟩
  · exact M.w666334 (M.v679485 (IsIntegral.of_mem_of_fg O hfg _ (hmem _)))
  · intro x hxw hx
    let xl : gen w := ⟨x, hxw⟩
    have w538510 : xl ∈ Subalgebra.toSubmodule O := w264725 xl (M.w572885 (M.w271630 hx))
    rw [hz] at w538510
    have w797950 : x ∈ (Submodule.span (w978860 M.w294808) (Set.range fun k => (z k : E.K)) : Set E.K) := by
      rw [M.w162823 z]; exact ⟨xl, w538510, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp w797950
    rw [← hc]
    refine Submodule.sum_mem _ fun k _ => ?_
    have hk : (k : ℕ) < G' g := lt_of_lt_of_le k.2 w907690
    have hzf : w733844 ⟨k, hk⟩ = (z k : E.K) := by simp only [w733844, Nat.mod_eq_of_lt k.2]
    have w239453 : c k • (z k : E.K) = (Subalgebra.inclusion M.w451058 (c k)) • w733844 ⟨k, hk⟩ := by
      rw [hzf]; rfl
    rw [w239453]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

end w439130.w364882
