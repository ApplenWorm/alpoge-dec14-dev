import P.M32477
import P.M75287
import P.M24513
import P.M50513

set_option autoImplicit false
open MvPolynomial IsLocalRing

theorem w675311.D.w640655 : w675311.D.w591775 → w675311.D.v698914 → w675311.D.v774258 → w675311.D.w930752 → w675311.D.w187943 := by
  intro o w130284 pr w249014 N n d a b K _ _ O I m s q G hG rk w601798
  have w582664 := o.sat
  by_cases nN : n + 1 ≤ N
  swap
  · refine ⟨0, 0, fun _ _ => isHomogeneous_zero _ _ _, fun k _ φ x x0 h => (nN ?_).elim⟩
    obtain ⟨w, i, -⟩ := s.smooth k φ x x0 h
    simpa using i.fintype_card_le_finrank
  obtain ⟨-, p0, w043532, E, c⟩ := w130284 N n d a b K O I m s
  refine w945029.v537254 p0 (fun f h => (w582664 N _ _).1 (Ideal.mem_map_of_mem _ h)) (fun c l => ?_) c w582664 o.gen o.cramer o.w679575 o.closure m
    (W.w858929.w830468 w582664 m) w043532 G hG nN w601798 rk (fun k _ φ => ?_) (fun k _ φ e γ ι κ μ l l' S S' => by rw [w676888.v472061 o.cramer]; rfl)
    fun k _ φ x x0 => ?_
  · rw [w156835, Ideal.mem_comap, map_C, (residue_eq_zero_iff c).2 ((O.valuation_lt_one_iff c).2 l), C_0]
    exact zero_mem _
  · have w747348 := fun J => ((w582664 N O J).2.2.2.2.2.2 k φ).2.1
    obtain ⟨e, -, r, -⟩ := (o.gen N O _ G).2.2.2 k φ
    refine (w249014 N n k _ ((I.comap (map O.subtype)).map (map φ)) (w910061 φ G) ⟨fun F _ ψ => ?_, fun F _ ψ x x0 h => ?_⟩
      (fun j => Ideal.mem_map_of_mem _ (w601798.le ((w582664 N O _).1 (Ideal.subset_span ⟨j, rfl⟩)))) ((r _).1 rk) fun F _ ψ x h => ?_).1
    · rw [Ideal.map_map, show (map ψ).comp (map φ) = map (ψ.comp φ) from RingHom.ext (map_map φ ψ)]
      exact s.integral F _
    · have h := (w747348 _ F ψ x).1.1 ⟨x0, h⟩
      rw [(w747348 _ F ψ x).2 h]
      exact s.smooth F _ x x0 h.2
    · rw [e] at h
      exact (w747348 _ F ψ x).1.2 (w601798 ▸ ((w582664 N O _).2.2.2.1 F _ x).1.2 ((w747348 _ F ψ x).1.1 h))
  · obtain ⟨k', _, φ', x', x1, h⟩ := pr N O k φ x x0
    refine ⟨k', _, φ'.comp (residue O), x', x1, fun z => ⟨x1, fun f hf => (eval₂_map _ _ _ _).symm.trans ?_⟩, h⟩
    exact (((w582664 N _ _).2.2.2.1 k' φ' x').1.2 ((((w582664 N O _).2.2.2.2.2.2 _ (residue O)).2.1 k' φ' x').1.2 z)).2 _ hf
