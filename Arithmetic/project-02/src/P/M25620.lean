module
public import P.M16176
public import P.M31654
public import P.M28838

@[expose] public section

noncomputable section

open NumberField Module Polynomial IntermediateField w563048.V w655421
open scoped Polynomial.Bivariate

namespace w439130.w250134

namespace w936449

variable {s : w119141} {d : ℕ} {Ω : Type} (V : w936449 s d Ω)

theorem w780867 (o : Ω) : (V.X o).v047965 (V.J o) (V.e o) := (V.admissible o).tov047965

theorem w777818 : ∃ G : s.σ.Γ → V.v276569[X][Y], (∀ c, (G c).Monic ∧ w856334 s.σ.w095456 (G c)) ∧
    ∀ c o, (G c).map (mapRingHom (V.v080867 o)) = (V.C o).G c := by
  choose G hG using fun c => w969739 (X := V.X) (J := V.J) (e := V.e) (la := V.w623496 c)
    s.σ.two_le V.w780867 (fun o => ⟨_, (V.C o).w400542 c⟩)
  exact ⟨G, fun c => ⟨(hG c).1, (hG c).2.1⟩,
    fun c o => ((hG c).2.2 o).w342427.v633342 ((V.C o).w400542 c).w342427⟩

theorem w130503 : ∃ t : ∀ o, (V.X o).F, (∀ o, t o ≠ 0) ∧ ∀ c j,
    w030277 V.X V.J V.e (V.w623496 s.σ.w827718) 4 fun o => t o • w816767 (V.e o) (V.w623496 c) j := by
  obtain ⟨t, ht, hb⟩ := w719126 (la := V.w623496 (s.σ.base 0)) (la' := V.w623496 (s.σ.base 1))
    s.σ.two_le V.w780867
    (fun o => ⟨_, _, (V.C o).w400542 _, (V.C o).w400542 _, (V.C o).covers⟩)
  refine ⟨t, ht, fun c j => ⟨fun o => ?_, ?_⟩⟩
  · refine Submodule.smul_mem _ _ ?_
    simp only [w816767, w807636]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [← nsmul_eq_mul]
    exact Submodule.smul_of_tower_mem _ _ ((V.w780867 o).span_eq ▸ Submodule.subset_span ⟨a, rfl⟩)
  · have e : (fun o => t o • w816767 (V.e o) (V.w623496 c) j /
        w093574 (V.X o).F (V.X o).x (w125730 (w816767 (V.e o) (V.w623496 s.σ.w827718))) ^ 4) =
        ∑ a, ((V.w623496 c j a : ℕ) : ∀ o, (V.X o).K) * fun o => t o • V.e o a /
          w093574 (V.X o).F (V.X o).x (w125730 (w816767 (V.e o) (V.w623496 s.σ.w827718))) ^ 4 := by
      funext o
      simp only [w816767, w807636, Finset.smul_sum, Finset.sum_div, Finset.sum_apply, Pi.mul_apply,
        Pi.natCast_apply]
      exact Finset.sum_congr rfl fun a _ => by rw [← mul_smul_comm, mul_div_assoc]
    rw [e]
    exact Subring.sum_mem _ fun a _ => Subring.mul_mem _ (natCast_mem _ _) (hb a).bounded

theorem w199251 {G : s.σ.Γ → V.v276569[X][Y]} (hG : ∀ c o, (G c).map (mapRingHom (V.v080867 o)) = (V.C o).G c)
    {k : ℕ} (hk : 0 < k) {w : ∀ o, (V.X o).K} (hw : w030277 V.X V.J V.e (V.w623496 s.σ.w827718) k w) :
    ∃ N : V.v276569[X][Y], w856334 (k * s.σ.w095456 ^ 2) N ∧ ∀ o,
      (V.X o).w383416 ((V.C o).w940468 s.σ.w827718) ((V.C o).w225255 s.σ.w827718) ((V.C o).G s.σ.w827718)
        k (w o) (N.map (mapRingHom (V.v080867 o))) := by
  obtain ⟨N, -, hN, hN'⟩ := hw.w125096 s.σ.two_le V.w780867 (fun o => ⟨_, (V.C o).w400542 _⟩)
    (G' := G s.σ.w827718) (fun o => by rw [hG]; exact (V.C o).w400542 _) hk
  refine ⟨N, hN, fun o => ?_⟩
  have := hN' o
  rwa [hG] at this

theorem w895283 {π : V.v276569[X]} (hπ : ∀ o, π.map (V.v080867 o) = (V.C o).π) {a : Fin s.β.r → V.v276569}
    (ha : ∀ o i, V.v080867 o (a i) = (V.C o).a i) :
    w609803.w188832 (fun o => (algebraMap (V.X o).F (V.X o).v911682).comp (V.v080867 o))
      (fun o => algebraMap (V.X o).K (V.X o).L ((V.C o).w940468 s.σ.w827718)) π a := by
  intro o
  have w000881 : aeval (algebraMap (V.X o).K (V.X o).L ((V.C o).w940468 s.σ.w827718))
      (π.map ((algebraMap (V.X o).F (V.X o).v911682).comp (V.v080867 o))) =
      algebraMap (V.X o).K (V.X o).L (aeval ((V.C o).w940468 s.σ.w827718) (V.C o).π) := by
    rw [← Polynomial.map_map, hπ, aeval_map_algebraMap, aeval_algebraMap_apply]
  have hai : ∀ i, ((algebraMap (V.X o).F (V.X o).v911682).comp (V.v080867 o)) (a i) =
      algebraMap (V.X o).F (V.X o).v911682 ((V.C o).a i) := fun i => by rw [RingHom.comp_apply, ha]
  refine ⟨fun i j hij => (V.C o).injective ((algebraMap (V.X o).F (V.X o).v911682).injective (by
    simpa only [hai] using hij)), fun P hP w713276 => ?_⟩
  rw [w000881] at w713276 ⊢
  exact (V.C o).branch _ rfl P hP fun i => by rw [← hai]; exact w713276 i

theorem w760200 (b : w201712 s V.v276569)
    (hG : ∀ c o, (b.w399135 c).map (mapRingHom (V.v080867 o)) = (V.C o).G c)
    (hπ : ∀ o, (w609803.w270279 b.branch).map (V.v080867 o) = (V.C o).π)
    (w751357 : w609803.v782116 b.branch b.core) (η : s.w114624) :
    ∃ (U : V.v276569[X][Y]) (D : V.v276569[X]), (∀ o, D.map (V.v080867 o) ≠ 0) ∧ b.w399135 (s.w702092 η) ∣
      U * (derivative (b.w399135 (s.w702092 η)) ^ s.σ.w095456 * Polynomial.C (derivative (b.w418377 η))) -
        Polynomial.C (D.comp (b.w393044 η)) := by
  have hρ : b.v200100 η * b.w774887 η = 1 := by
    rcases η with c | v
    · simp [w201712.v200100, w201712.w774887]
    · exact w751357.inverse _ _ v.2.1.symm
  have hn : 0 < s.σ.w095456 := lt_of_lt_of_le (by norm_num) s.σ.w234588
  refine w314732.w508572 (x := fun o => (V.C o).w940468 (s.w702092 η))
    (y := fun o => (V.C o).w225255 (s.w702092 η)) hn (s.w640541 η) (b.w941847 _)
    (fun o => by rw [hG]; exact ((V.C o).w400542 _).w342427) (b.w593839 η) hρ _ fun o => ?_
  have hP := ((V.C o).w400542 (s.w702092 η)).v915263.2.1
  rw [Polynomial.map_mul, Polynomial.map_pow, ← derivative_map, hG, map_mul, map_pow, Polynomial.map_C,
    aevalAeval_C]
  refine mul_ne_zero (pow_ne_zero _ hP) ?_
  rcases η with c | v
  · simp [w201712.w418377]
  · have w162620 : (b.w418377 (.inr v)).map (V.v080867 o) = (V.C o).π := hπ o
    rw [coe_mapRingHom, ← derivative_map, w162620]
    intro h0
    have hd : ((V.C o).π).natDegree = s.β.d := le_antisymm (V.C o).monic.2
      (le_natDegree_of_ne_zero (by rw [(V.C o).monic.1]; exact one_ne_zero))
    have hD : derivative (V.C o).π = 0 :=
      transcendental_iff.1 ((V.C o).w548443 s.σ.w827718) _ h0
    have := derivative_eq_zero.1 hD
    have := s.β.d_pos
    omega

end w936449

end w439130.w250134
