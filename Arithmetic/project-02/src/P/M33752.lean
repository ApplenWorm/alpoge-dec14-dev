module
public import P.M01369
public import P.M13499
public import P.M37002

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open scoped Polynomial.Bivariate

namespace w439130.w250134

namespace w936449

variable {s : w119141} {d : ℕ} {Ω : Type} (V : w936449 s d Ω)

abbrev w631282 (c : s.σ.Γ) : Subring (∀ o, (V.X o).K) :=
  w179269 (fun o => (V.X o).F) V.J (fun o => (V.C o).w940468 c) fun o => (V.C o).w225255 c

theorem w189948 (c : s.σ.Γ) (o : Ω) : ∃ G, (V.X o).w889952 (V.e o) (V.w623496 c) G :=
  ⟨_, (V.C o).w400542 c⟩

theorem v634792 (o : Ω) : (V.X o).v047965 (V.J o) (V.e o) :=
  (V.admissible o).tov047965

theorem w854409 (c : s.σ.Γ) : ∃ G : V.v276569[X][Y], G.Monic ∧
    ∀ o, (V.C o).G c = G.map (mapRingHom (w314732.v080867 o)) := by
  obtain ⟨G, hm, -, hG⟩ := w969739 s.σ.two_le V.v634792 (V.w189948 c)
  exact ⟨G, hm, fun o => ((V.C o).w400542 c).w342427.v633342 (hG o).w342427⟩

theorem w177011 (c c' : s.σ.Γ) : V.w631282 c ≤ V.w631282 c' := by
  obtain ⟨hx, hy⟩ := w921644 s.σ.two_le V.v634792 (V.w189948 c') (V.w623496 c)
  exact w179269.v457704 hx hy

theorem w713358 {x y w : ∀ o, (V.X o).K} (hw : w ∈ w179269 (fun o => (V.X o).F) V.J x y)
    (Q : V.v276569[X]) :
    (fun o => aeval (w o) (Q.map (w314732.v080867 o))) ∈ w179269 (fun o => (V.X o).F) V.J x y := by
  convert w179269.w390377 hw hw (Polynomial.C Q) using 1
  funext o
  rw [w576631, Polynomial.map_C, aevalAeval_C]
  rfl

theorem w913582 : ∃ Q : V.v276569[X], Q.natDegree ≤ s.β.d ∧ ∀ o, Q.map (w314732.v080867 o) = (V.C o).π :=
  w314732.w176930 _ _ (fun o => (V.C o).monic.2) V.w949280

theorem v832059 (c : s.σ.Γ) : (fun o => (V.C o).v969489 c) ∈ V.w631282 c := by
  obtain ⟨G, -, hG⟩ := V.w854409 c
  convert w179269.v132512 (F := fun o => (V.X o).F) (H := V.J) (x := fun o => (V.C o).w940468 c)
    (y := fun o => (V.C o).w225255 c) (derivative G) using 1
  funext o
  rw [w576631, w433795.v969489, hG o, derivative_map]

theorem w242654 (η : s.w114624) : (fun o => (V.C o).w384502 η) ∈ V.w631282 s.σ.w827718 := by
  rcases η with c | v
  · exact (w921644 s.σ.two_le V.v634792 (V.w189948 s.σ.w827718) (V.w623496 c)).1
  · obtain ⟨Q, -, hQ⟩ := V.w913582
    have hπ := V.w713358 (w179269.w746649 (F := fun o => (V.X o).F) (H := V.J)
      (x := fun o => (V.C o).w940468 s.σ.w827718) (y := fun o => (V.C o).w225255 s.σ.w827718)) Q
    have ha : ∀ i, (fun o => algebraMap (V.X o).F (V.X o).K ((V.C o).a i)) ∈ V.w631282 s.σ.w827718 :=
      fun i => w179269.w509576 (⟨_, V.w070338 i⟩ : V.v276569)
    convert w179269.v863220 (sub_mem hπ (ha v.1.2.1)) (sub_mem (ha v.1.2.2) (ha v.1.2.1)) using 1
    funext o
    simp [w433795.w384502, hQ]

theorem w411102 (η : s.w114624) : (fun o => (V.C o).w906116 η) ∈ V.w631282 s.σ.w827718 := by
  rcases η with c | v
  · exact pow_mem (V.w177011 c _ (V.v832059 c)) _
  · let r : w483981 (Fin s.β.r) → V.v276569 := fun q => ⟨fun o => v370472.w252216 (V.C o).a q, by
      have ha := V.w070338
      convert mul_mem (sub_mem (ha q.1) (ha q.2.1)) (w314732.v400669 (sub_mem (ha q.2.2.1) (ha q.2.2.2)))
        using 1
      funext o
      simp [v370472.w252216, div_eq_mul_inv]⟩
    convert V.w713358 (V.w242654 (.inr v)) (w473284 r v) using 1
    funext o
    rw [← w654586]
    rfl

theorem w205027 (η : s.w114624) {k : ℕ} {f : ∀ o, (V.X o).K}
    (hf : w030277 V.X V.J V.e (V.w623496 s.σ.w827718) k f) :
    (fun o => ((V.C o).v761929 η).triv k (f o)) ∈ V.w631282 s.σ.w827718 := by
  obtain ⟨G, -, hG⟩ := V.w854409 s.σ.w827718
  have hr := w179269.w950489 (G := G) (fun o => by
    rw [← hG o]; exact ((V.C o).w400542 _).w342427) (fun o => w093574 (V.X o).F (V.X o).x) (V.w242654 η)
  have := mul_mem (mul_mem hf.bounded (pow_mem (V.w411102 η) k)) (pow_mem (w179269.v400669 hr) k)
  convert this using 1
  funext o
  obtain ⟨h1, h2⟩ := (V.C o).w933641 η
  have h0 := ((V.C o).w400542 s.σ.w827718).v915263.2.2
  have hq := right_ne_zero_of_mul_eq_one h2
  have ht := eq_inv_of_mul_eq_one_left h2
  simp only [Frame.w898769, w433795.v761929, Pi.mul_apply, Pi.pow_apply]
  rw [ht]
  field_simp
  ring

theorem w570277 (hT : w177396) (η : s.w114624) {k m : ℕ} {b : Fin m → ∀ o, (V.X o).K}
    (hb : ∀ a, w030277 V.X V.J V.e (V.w623496 s.σ.w827718) k (b a)) (γ : Fin m → ℕ) (i : ℕ) :
    (fun o => ((((V.C o).w215121 hT).frame η).w021049
      (∏ a, (((V.C o).w215121 hT).frame η).triv k (b a o) ^ γ a)).coeff i) ∈
        w314732 (fun o => (V.X o).F) V.J := by
  rcases isEmpty_or_nonempty Ω with w976298 | ⟨⟨w737203⟩⟩
  · convert zero_mem (w314732 (fun o => (V.X o).F) V.J)
  have hu : (fun o => ∏ a, ((V.C o).v761929 η).triv k (b a o) ^ γ a) ∈ V.w631282 (s.w702092 η) := by
    refine V.w177011 s.σ.w827718 _ ?_
    convert prod_mem fun a (_ : a ∈ Finset.univ) => pow_mem (V.w205027 η (hb a)) (γ a) using 1
    funext o
    simp [Finset.prod_apply]
  have hreg : ∀ o, ((V.C o).v761929 η).v024771 (∏ a, ((V.C o).v761929 η).triv k (b a o) ^ γ a) := fun o =>
    IsIntegral.prod _ fun a _ => (((V.C o).w728106 hT k).isBounded η (b a o) ((hb a).mem o)).1.pow _
  obtain ⟨G, w723505, hG⟩ := V.w854409 (s.w702092 η)
  have w795580 : G.natDegree = s.σ.w095456 := by
    rw [← w723505.natDegree_map (mapRingHom (w314732.v080867 w737203)), ← hG w737203,
      ((V.C w737203).w400542 _).v416253 s.σ.two_le]
    rfl
  have w932139 : w829881 s.σ.w095456 G := ⟨by rw [← w795580]; exact w723505.coeff_natDegree, w795580.le⟩
  have hn : 0 < s.σ.w095456 := by
    have := s.σ.two_le
    unfold v088177.w095456
    omega
  have hxy : ∀ o, w309741 ((V.C o).w940468 (s.w702092 η)) ((V.C o).w225255 (s.w702092 η))
      (G.map (mapRingHom (w314732.v080867 o))) := fun o => by
    rw [← hG o]
    exact ((V.C o).w400542 _).w342427
  rcases η with c | v
  · let L : w390194 Empty V.v276569 := ⟨G, Polynomial.X, 0, 1, 1, 1, Empty.elim, Empty.elim⟩
    exact w768190 (L := L) hn one_pos ⟨w932139, ⟨coeff_X_one, natDegree_X_le⟩, mul_one 1⟩
      hxy (fun o => by simp [L, w390194.w560990, w390194.v724479, w390194.w393044, w433795.v761929,
        w433795.w384502, w119141.w702092]) hu hreg i
  · obtain ⟨Q, w308868, hQ⟩ := V.w913582
    have ha := V.w070338
    have w713276 : ∀ o, (V.C o).a v.1.2.2 - (V.C o).a v.1.2.1 ≠ 0 := fun o =>
      sub_ne_zero.2 ((V.C o).injective.ne (Ne.symm v.2.1))
    let L : w390194 Empty V.v276569 := ⟨G, Q, ⟨_, ha v.1.2.1⟩, ⟨_, sub_mem (ha v.1.2.2) (ha v.1.2.1)⟩,
      ⟨_, w314732.v400669 (sub_mem (ha v.1.2.2) (ha v.1.2.1))⟩, 1, Empty.elim, Empty.elim⟩
    have w928854 : w829881 s.β.d Q := ⟨Subtype.ext <| funext fun o => by
      simpa [coeff_map, (V.C o).monic.1] using congrArg (fun P => P.coeff s.β.d) (hQ o), w308868⟩
    have hunit : L.ρ * L.w609053 = 1 := Subtype.ext <| funext fun o => by
      simp [L, w713276 o]
    exact w768190 (L := L) hn s.β.d_pos ⟨w932139, w928854, hunit⟩
      hxy (fun o => by simp [L, w390194.w560990, w390194.v724479, w390194.w393044, w433795.v761929,
        w433795.w384502, w119141.w702092, hQ, div_eq_inv_mul]) hu hreg i

end w936449

end w439130.w250134
