import P.M28213

open Set w439130.w705092.Order w439130.w705092.v256363 w439130.w705092.w823593

namespace w439130.w705092.w494574.w561867

variable {k d n : ℕ}

private lemma w794508 (hW : w014962) (hF : w031371) (Q : w032377 k (d + 2)) (u : w767388 k (d + 2))
    (v : Fin k) : ¬v556251 (Q.ε u) .univ v := by
  intro w573381
  have w161146 : w141930 (Q.ε u) := (Q.edges u).1
  have w264725 : ∀ w, v556251 (Q.ε u) .univ w := by
    intro w
    obtain ⟨m, hm⟩ := w161146.2 v w
    obtain ⟨n, hn, hn1⟩ := w573381
    refine ⟨n, hn, ?_⟩
    have L := hW d (Fin k) (Q.ε u) v
    have w519863 : v380217 (Q.ε u) v (v394181 .univ ^ n) = v := by
      rw [← (L.2.2.2.2 (v394181 .univ ^ n)).2.1, hn1, L.2.1]
    have e1 := ((L.2.2.2.2 (v394181 .univ ^ n)).1 (v394181 .univ ^ m)).2
    have e2 := ((L.2.2.2.2 (v394181 .univ ^ m)).1 (v394181 .univ ^ n)).2
    rw [w519863, hn1, one_mul] at e1
    rw [hm, ← pow_mul_comm, e1] at e2
    exact (mul_eq_left.mp e2.symm)
  have h := (hF d (Fin k) (Q.ε u) .univ w161146.1).2 w264725
  have hc : 0 < w639045 (Q.ε u) (Finset.univ : Finset (Fin (d + 2))) := by
    unfold w639045
    have : Nonempty (Quot fun v w => v380217 (Q.ε u) v (v394181 (Finset.univ : Finset (Fin (d + 2)))) = w) :=
      ⟨Quot.mk _ ⟨0, Q.pos⟩⟩
    exact Nat.card_pos
  have hk := Q.w236986
  simp only [Finset.card_univ, Fintype.card_fin] at h
  omega

private lemma w987272 (hE : v859096) (Q : w653334 k d n) (u : w514595 k (d + 2) n) :
    ∃ π : Order.v895175 (d + n + 2) →* Order.v895175 (d + 2),
      (∀ S, π (v394181 S) = v394181 {i | Q.j u i ∈ S}) ∧
      ∀ v g, v380217 (Q.ε u.w482450) v (π g) = v380217 (Q.ε' u) v g ∧
        v809484 (Q.ε u.w482450) v (π g) = π (v809484 (Q.ε' u) v g) := by
  obtain ⟨π, _σ, w999493, w116512, w005232, w573381⟩ := hE d (d + n) (Fin k) (Q.j u) (Q.ε u.w482450) (Q.ε' u) (Q.extend u)
  exact ⟨π, w005232, fun v g => (w573381 v).1 g⟩

open Classical in
theorem w391104 : w198092 := by
  intro w265778 w778486 w248515 k d n Q
  refine ⟨?_, fun u => ?_⟩
  · have hQ := (w248515 k (d + 2) n (d + n + 2) Q.pos (by omega)).1
    refine continuous_induced_rng.2 ?_
    have heq : (Subtype.val ∘ Q.all) = (w802733 (d + n + 2)) ∘ Subtype.val := by
      funext u
      exact Q.all_eq u
    rw [heq]
    exact (continuousOn_univ.mp hQ.continuousOn).comp continuous_subtype_val
  obtain ⟨π, w005232, hπ⟩ := w987272 w778486.erase Q u
  have w161146 : w141930 (Q.ε u.w482450) := (Q.edges u.w482450).1
  have huniv : π (v394181 .univ) = v394181 .univ := by
    rw [w005232]
    congr 1
    ext i
    simp
  have w713276 : ∀ v, ¬v556251 (Q.ε u.w482450) .univ v :=
    w794508 w265778.w246779.w649264 w265778.w246779.w560707 Q.tow032377 u.w482450
  refine ⟨fun v w => ?_, fun v => ⟨w713276 v, ?_⟩, fun a b h v hadm => ?_⟩
  · obtain ⟨m, hm⟩ := w161146.2 v w
    exact ⟨m, by rw [← (hπ v _).1, map_pow, huniv, hm]⟩
  · rintro ⟨m, hm0, hm⟩
    exact w713276 v ⟨m, hm0, by rw [← huniv, ← map_pow, (hπ v _).2, hm, map_one]⟩
  · have hM := (Q.edges u.w482450).2.2 a b h v hadm
    refine hM.trans ?_
    rw [← (hπ v _).1, w005232]
    congr 2
    ext i
    simp [v352400.at, Q.branch u i]

end w439130.w705092.w494574.w561867
