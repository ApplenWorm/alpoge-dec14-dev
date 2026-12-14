module
public import P.M25620
public import P.M87185
public import P.M50570

@[expose] public section

noncomputable section

open NumberField Module Polynomial IntermediateField w563048.V w655421
open scoped Polynomial.Bivariate

namespace w439130.w250134

namespace w936449

variable {s : w119141} {d : ℕ} {Ω : Type} (V : w936449 s d Ω)

abbrev w679274 (o : Ω) : V.v276569 →+* (V.X o).v911682 :=
  (algebraMap (V.X o).F (V.X o).v911682).comp (V.v080867 o)

theorem w992105 (o : Ω) (p : V.v276569[X][Y]) :
    p.map (mapRingHom (V.w679274 o)) =
      (p.map (mapRingHom (V.v080867 o))).map (mapRingHom (algebraMap (V.X o).F (V.X o).v911682)) := by
  rw [Polynomial.map_map, mapRingHom_comp]

end w936449

namespace w084521

variable {hT : w177396} {s : w119141} {d : ℕ} {Ω : Type}

theorem w066877 (hs : s.w026923) (V : w084521 hT s d Ω) :
    ∃ (x : s.σ.w420227 → V.v276569) (y : s.β.w204133 → V.v276569)
      (w925012 : ∀ k : v413650 s.σ.g, Fin (w406514 s.σ.g k.1) → v126896 (k.1 * s.σ.w095456 ^ 2) → V.v276569)
      (t : ∀ o, (V.X o).F) (W : s.σ.w380327 → ∀ o, (V.X o).K),
      v088177.Core x ∧ w609803.v782116 y x ∧ (∀ k, v088177.v754733 x (fun a => s.basis ⟨k, a⟩) (w925012 k)) ∧
      (∀ c o, (v088177.w399135 x c).map (mapRingHom (V.v080867 o)) = (V.C o).G c) ∧
      (∀ o, (w609803.w270279 y).map (V.v080867 o) = (V.C o).π) ∧
      (∀ o i, V.v080867 o (w609803.w527508 y i) = (V.C o).a i) ∧ (∀ o, t o ≠ 0) ∧
      (∀ o i, W (s.basis i) o = V.f o i) ∧ (∀ o c j, W (s.σ.s c j) o = t o • w816767 (V.e o) (V.w623496 c) j) ∧
      ∀ o c u, u ∉ Set.range s.β.w776222 →
        aevalAeval ((V.C o).w940468 c) ((V.C o).w225255 c) ((v088177.w136368 x c u).map (mapRingHom (V.v080867 o))) *
          w093574 (V.X o).F (V.X o).x ((V.C o).w940468 c) ^ s.σ.wt u =
        W u o * (V.C o).v969489 c ^ (s.σ.wt u * s.σ.w095456) := by
  classical
  obtain ⟨G, -, w039175⟩ := V.w777818
  obtain ⟨t, w846707, w802162⟩ := V.w130503
  choose w102596 w291209 using fun w391106 : s.σ.Γ × Fin 3 => V.w199251 w039175 (by norm_num : 0 < 4) (w802162 w391106.1 w391106.2)
  choose w219439 w285842 using fun i : w962455 s.σ.g =>
    V.w199251 w039175 (lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.1 i.1.2).1) (V.bounded i)
  have hinj : Function.Injective (Sum.elim (fun w391106 : s.σ.Γ × Fin 3 => s.σ.s w391106.1 w391106.2) s.basis) := hs.injective
  obtain ⟨W, hW⟩ : ∃ W : s.σ.w380327 → ∀ o, (V.X o).K, W = Function.extend
      (Sum.elim (fun w391106 : s.σ.Γ × Fin 3 => s.σ.s w391106.1 w391106.2) s.basis)
      (Sum.elim (fun w391106 o => t o • w816767 (V.e o) (V.w623496 w391106.1) w391106.2) fun i o => V.f o i) 0 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : s.σ.w380327 → V.v276569[X][Y], N = Function.extend
      (Sum.elim (fun w391106 : s.σ.Γ × Fin 3 => s.σ.s w391106.1 w391106.2) s.basis) (Sum.elim w102596 w219439) 0 := ⟨_, rfl⟩
  have w703229 : ∀ o i, W (s.basis i) o = V.f o i := fun o i => by
    rw [hW]; exact congrFun (hinj.extend_apply _ _ (Sum.inr i)) o
  have w292249 : ∀ o c j, W (s.σ.s c j) o = t o • w816767 (V.e o) (V.w623496 c) j := fun o c j => by
    rw [hW]; exact congrFun (hinj.extend_apply _ _ (Sum.inl (c, j))) o
  have w556780 : ∀ u, w856334 (s.σ.wt u * s.σ.w095456 ^ 2) (N u) ∧ ∀ o, W u o ∈ (V.X o).w404988 (s.σ.wt u) ∧
      (V.X o).w383416 ((V.C o).w940468 s.σ.w827718) ((V.C o).w225255 s.σ.w827718)
        ((V.C o).G s.σ.w827718) (s.σ.wt u) (W u o) ((N u).map (mapRingHom (V.v080867 o))) := by
    intro u
    by_cases hu : ∃ z, Sum.elim (fun w391106 : s.σ.Γ × Fin 3 => s.σ.s w391106.1 w391106.2) s.basis z = u
    · obtain ⟨z, rfl⟩ := hu
      rw [hW, hN, hinj.extend_apply, hinj.extend_apply]
      rcases z with ⟨c, j⟩ | i
      · simp only [Sum.elim_inl, s.σ.w778034]
        exact ⟨(w291209 (c, j)).1, fun o => ⟨(w802162 c j).mem o, (w291209 (c, j)).2 o⟩⟩
      · simp only [Sum.elim_inr, s.w028586]
        exact ⟨(w285842 i).1, fun o => ⟨(V.bounded i).mem o, (w285842 i).2 o⟩⟩
    · rw [hW, hN, Function.extend_apply' _ _ _ hu, Function.extend_apply' _ _ _ hu]
      refine ⟨fun i j h => absurd (by simp) h, fun o => ⟨zero_mem _, ⟨by simp, fun i j h => absurd (by simp) h,
        by simp⟩⟩⟩
  have hat := fun o => (V.C o).v130188 (w846707 o) (fun u => ((w556780 u).2 o).1) (fun u => ((w556780 u).2 o).2)
    (fun c j => w292249 o c j)
  have w786050 : s.σ.w983577 V.w679274 (fun o => algebraMap (V.X o).K (V.X o).L ((V.C o).w940468 s.σ.w827718))
      (fun o => algebraMap (V.X o).K (V.X o).L ((V.C o).w225255 s.σ.w827718)) G N := by
    intro o
    simp only [V.w992105, w039175]
    exact (hat o).1
  have hB : v140110 V.w679274 := w206672 (fun o => (V.X o).F) V.J (fun o => (V.X o).v911682)
  obtain ⟨π, -, hπ⟩ := w314732.w176930 (fun o => (V.C o).π) s.β.d (fun o => (V.C o).monic.2)
    V.w949280
  have w473474 : w829881 s.β.d π := w314732.w364123.w961559 fun o => by
    rw [hπ o]; exact (V.C o).monic
  have w768197 := V.w895283 hπ (a := fun i => ⟨fun o => (V.C o).a i, V.w070338 i⟩) fun o i => rfl
  obtain ⟨x, y, w359813, w061005, w572590, hnum, w724196, w107972, w312553⟩ :=
    w609803.w144128 s.β hs.w865349 hs.w215328 w786050 hB (fun u => (w556780 u).1) w473474.1 w473474.2 w768197
  have hbasis : ∀ i, s.basis i ∉ Set.range s.β.w776222 := fun i ⟨l, hl⟩ => hs.ne l i hl
  have w114966 : ∀ c j, s.σ.s c j ∉ Set.range s.β.w776222 := fun c j ⟨l, hl⟩ => hs.w215328.ne c j l hl
  have hind : ∀ k : v413650 s.σ.g, ∃ L : Fin (w406514 s.σ.g k.1) → v126896 (k.1 * s.σ.w095456 ^ 2) → V.v276569,
      v088177.v754733 x (fun a => s.basis ⟨k, a⟩) L := by
    intro k
    refine w312553.w738133 hB (fun a => s.w028586 ⟨k, a⟩) le_rfl fun o => ?_
    have hδ := left_ne_zero_of_mul_eq_one ((V.C o).w464622 s.σ.w827718)
    have hli := w807277 (V.X o).v911682 (V.X o).L
      (V.reduced o k).linearIndependent
    have e : ∀ a, s.σ.w487675 V.w679274
        (fun o => algebraMap (V.X o).K (V.X o).L ((V.C o).w940468 s.σ.w827718))
        (fun o => algebraMap (V.X o).K (V.X o).L ((V.C o).w225255 s.σ.w827718)) (v088177.w399135 x) o k.1
        (v088177.w872776 x (s.basis ⟨k, a⟩)) = algebraMap (V.X o).K (V.X o).L (V.f o ⟨k, a⟩) *
          w093574 (V.X o).v911682 (algebraMap (V.X o).K (V.X o).L ((V.C o).w940468 s.σ.w827718))
            (algebraMap (V.X o).K (V.X o).L (V.X o).x) ^ k.1 := by
      intro a
      have hN' := ((w556780 (s.basis ⟨k, a⟩)).2 o).2
      rw [s.w028586, w703229] at hN'
      simp only [v088177.w487675, v088177.w777204]
      rw [hnum _ (hbasis _), w572590, V.w992105, V.w992105, w039175]
      exact (V.C o).w704476 _ hN'
    simp only [e]
    exact hli.map' (LinearMap.mulRight (V.X o).v911682 _)
      (LinearMap.ker_eq_bot.2 (mul_left_injective₀ (pow_ne_zero _ hδ)))
  choose w925012 w620509 using hind
  have w900683 : ∀ o c u, u ∉ Set.range s.β.w776222 →
      aevalAeval ((V.C o).w940468 c) ((V.C o).w225255 c) ((v088177.w136368 x c u).map (mapRingHom (V.v080867 o))) *
        w093574 (V.X o).F (V.X o).x ((V.C o).w940468 c) ^ s.σ.wt u =
      W u o * (V.C o).v969489 c ^ (s.σ.wt u * s.σ.w095456) := by
    intro o c u hu
    have e1 : ∀ c, v088177.w399135 (fun l => V.w679274 o (x l)) c =
        ((V.C o).G c).map (mapRingHom (algebraMap (V.X o).F (V.X o).v911682)) := fun c => by
      rw [v088177.w009146, w572590, V.w992105, w039175]
    have e2 : ∀ u, u ∉ Set.range s.β.w776222 → v088177.w872776 (fun l => V.w679274 o (x l)) u =
        ((N u).map (mapRingHom (V.v080867 o))).map (mapRingHom (algebraMap (V.X o).F (V.X o).v911682)) :=
      fun u hu => by rw [v088177.w872776, v088177.w415323, ← v088177.w872776, hnum u hu, V.w992105]
    have w791086 : v088177.w399135 (fun l => V.w679274 o (x l)) =
        fun c => (v088177.w399135 x c).map (mapRingHom (V.w679274 o)) :=
      funext fun c => v088177.w009146 _ _ _
    have w376330 : v088177.w872776 (fun l => V.w679274 o (x l)) =
        fun u => (v088177.w872776 x u).map (mapRingHom (V.w679274 o)) :=
      funext fun u => v088177.w415323 _ _ _ _
    have hA := w312553 o
    rw [← w791086, ← w376330] at hA
    have w078978 := (w359813.map (V.w679274 o)).w245800 hA
    have hcs : ∀ c, s.σ.w462496 (algebraMap (V.X o).K (V.X o).L ((V.C o).w940468 s.σ.w827718))
        (algebraMap (V.X o).K (V.X o).L ((V.C o).w225255 s.σ.w827718))
        (v088177.w399135 (fun l => V.w679274 o (x l))) (v088177.w872776 (fun l => V.w679274 o (x l))) c =
        s.σ.w462496 (algebraMap (V.X o).K (V.X o).L ((V.C o).w940468 s.σ.w827718))
        (algebraMap (V.X o).K (V.X o).L ((V.C o).w225255 s.σ.w827718))
        (fun c => ((V.C o).G c).map (mapRingHom (algebraMap (V.X o).F (V.X o).v911682)))
        (fun u => ((N u).map (mapRingHom (V.v080867 o))).map (mapRingHom (algebraMap (V.X o).F (V.X o).v911682))) c :=
      fun c => funext fun j => by
        simp only [v088177.w462496, v088177.w777204]
        rw [e1, e2 _ (w114966 c j)]
    refine (V.C o).w496946 w078978 e1 (fun c => ?_) (fun c => ?_) (e2 u hu) ((w556780 u).2 o).2 c
      (by rw [v088177.w415323, V.w992105])
    · simp only [v088177.w940468]
      rw [hcs]
      exact (hat o).2.1 c
    · simp only [v088177.w225255]
      rw [hcs]
      exact (hat o).2.2 c
  exact ⟨x, y, w925012, t, W, w359813, w061005, w620509, fun c o => by rw [w572590, w039175], fun o => by rw [w724196, hπ],
    fun o i => by rw [w107972]; rfl, w846707, w703229, w292249, w900683⟩

end w084521

end w439130.w250134
