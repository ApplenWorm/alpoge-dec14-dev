import P.M55303

namespace w439130.w285463.v296206
open CategoryTheory AlgebraicGeometry Module Height v861911

theorem w812513 : w010187 := by
  intro Γ w667821 Φ n N f w357546
  obtain ⟨ν, P, cover⟩ := Γ.w581282 Φ.tow919280
  choose c hc using fun j l => w667821 Φ (P j).tow289150 ((P j).u l) n N f w357546
  refine ⟨∑ j, ∑ l, c j l, fun E L _ _ _ _ q W p z G a α w240406 pl _ val => ?_⟩
  obtain ⟨j, m⟩ := TopologicalSpace.Opens.mem_iSup.1 (cover.ge (Set.mem_univ (v586620 q)))
  have e : Φ.π (v586620 q) = v586620 (p 0 ≫ Φ.π) :=
    (congrArg v586620 w240406.w630204.1).trans (congrArg (p 0 ≫ Φ.π) (Subsingleton.elim (α := Spec (.of E)) _ _))
  obtain ⟨g, w894435, b⟩ := ((P j).smooth _ ((P j).le m)).1 (e.symm ▸ w240406.w630204.2.2.2)
  obtain ⟨φ, hφ⟩ := ((Γ.w660601 _ (P j).U L).1 q).1 m
  let ψ : (P j).B →+* L := φ
  have k : ψ (algebraMap (P j).A (P j).B g) ≠ 0 :=
    (hφ _).2.2 ((Scheme.basicOpen_appLE Φ.π _ _ (P j).le g).ge ⟨m, b⟩)
  rw [(P j).eq' g w894435, map_sum] at k
  obtain ⟨l, -, k⟩ := Finset.exists_ne_zero_of_sum_ne_zero k
  rw [map_mul] at k
  exact (hc j l E L q W p z G a α w240406 pl ((hφ _).2.1 (right_ne_zero_of_mul k)) val).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans (Finset.single_le_sum
      (f := fun j => ∑ l, c j l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)))) (add_nonneg (add_nonneg (Finset.sum_nonneg
        fun _ _ => zero_le_logHeight₁ _) (Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _)) (Nat.cast_nonneg _)))

end w439130.w285463.v296206
