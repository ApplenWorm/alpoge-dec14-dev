module
public import P.M90593
public import P.M01369
public import P.M37002
public import P.M06574

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {s : w119141} {d : ℕ} {Ω : Type}

namespace w936449

variable (V : w936449 s d Ω)

private theorem w608628 : 0 < s.σ.w095456 := by
  have := s.σ.two_le
  unfold v088177.w095456
  omega

private theorem w714715 (c : s.σ.Γ) :
    ∃ G : V.v276569[X][Y], w829881 s.σ.w095456 G ∧ ∀ o, G.map (mapRingHom (V.v080867 o)) = (V.C o).G c := by
  obtain ⟨G, -, -, hG⟩ := w969739 (la := V.w623496 c) s.σ.two_le
    (fun o => (V.admissible o).tov047965) (fun o => ⟨_, (V.C o).w400542 c⟩)
  have w428092 : ∀ o, G.map (mapRingHom (V.v080867 o)) = (V.C o).G c := fun o =>
    (hG o).w342427.v633342 ((V.C o).w400542 c).w342427
  refine ⟨G, w314732.w364123.polynomial.w961559 fun o => ?_, w428092⟩
  rw [w428092]
  exact w597581 ((V.C o).w400542 c).w342427.monic
    (((V.C o).w400542 c).v416253 s.σ.two_le)

private theorem v768555 (A : s.σ.Γ) {w : ∀ o, (V.X o).K}
    (hw : w ∈ w179269 (fun o => (V.X o).F) V.J (fun o => (V.C o).w940468 A) fun o => (V.C o).w225255 A)
    {N : ∀ o, (V.X o).F[X][Y]} (hN : ∀ o, (V.C o).w169129 A (N o) (w o)) :
    ∃ q : V.v276569[X][Y], ∀ o, q.map (mapRingHom (V.v080867 o)) = N o := by
  obtain ⟨G, w723505, hG⟩ := w714715 V A
  obtain ⟨P, Q, h⟩ := hw
  refine w314732.w185212 (x := fun o => (V.C o).w940468 A)
    (y := fun o => (V.C o).w225255 A) w608628 w723505
    (fun o => by rw [hG]; exact ((V.C o).w400542 A).w342427) Q P (fun o => (h o).1) N
    (fun o => (hN o).degree_lt) fun o => ?_
  have h2 := (h o).2
  rw [w576631, w576631] at h2
  rw [map_sub, map_mul, (hN o).eq, h2, sub_self]

private theorem w255602 (A B : s.σ.Γ) (j : Fin 3) :
    (fun o => (V.C o).w975593 A B j) ∈
      w179269 (fun o => (V.X o).F) V.J (fun o => (V.C o).w940468 A) fun o => (V.C o).w225255 A := by
  have : (fun o => (V.C o).w975593 A B j) =
      ∑ a, ((V.w623496 B j a : ℕ) : ∀ o, (V.X o).K) * fun o => V.e o a / w816767 (V.e o) (V.w623496 A) 0 := by
    funext o
    simp [w433795.w975593, w816767, w807636, Finset.sum_div, mul_div_assoc]
  rw [this]
  exact sum_mem fun a _ => mul_mem (natCast_mem _ _) (w628980 s.σ.two_le
    (fun o => (V.admissible o).tov047965) (fun o => ⟨_, (V.C o).w400542 A⟩) a)

private theorem v832059 (A c : s.σ.Γ) :
    (fun o => (V.C o).v969489 c) ∈
      w179269 (fun o => (V.X o).F) V.J (fun o => (V.C o).w940468 A) fun o => (V.C o).w225255 A := by
  obtain ⟨G, -, hG⟩ := w714715 V c
  obtain ⟨hu, w573381⟩ := w921644 s.σ.two_le (fun o => (V.admissible o).tov047965)
    (fun o => ⟨_, (V.C o).w400542 A⟩) (V.w623496 c)
  convert w179269.w390377 hu w573381 (derivative G) using 1
  funext o
  rw [w576631, ← derivative_map, hG]

private theorem w713358 (A : s.σ.Γ) (p : V.v276569[X]) :
    (fun o => aeval ((V.C o).w940468 A) (p.map (V.v080867 o))) ∈
      w179269 (fun o => (V.X o).F) V.J (fun o => (V.C o).w940468 A) fun o => (V.C o).w225255 A := by
  convert w179269.v132512 (F := fun o => (V.X o).F) (H := V.J) (x := fun o => (V.C o).w940468 A)
    (y := fun o => (V.C o).w225255 A) (Polynomial.C p) using 1
  funext o
  simp [w576631]

private theorem w550460 (A : s.σ.Γ) (o : Ω) :
    ∃ N, (V.C o).w169129 A N
      (aeval ((V.C o).w940468 A) ((V.C o).w739387 A ^ s.w441915) / (V.C o).v969489 A ^ s.σ.w095456) := by
  have hpd : 0 < s.σ.w095456 := w608628
  have hle : s.σ.w095456 ≤ s.w441915 := by
    unfold w119141.w441915
    nlinarith
  have hP := ((V.C o).w400542 A).w342427
  have w795580 : ((V.C o).G A).natDegree = s.σ.w095456 := ((V.C o).w400542 A).v416253 s.σ.two_le
  obtain ⟨U, W, hUW⟩ := w570018 (n := s.σ.w095456) (G := (V.C o).G A) hpd w795580.le
  have hY : (V.C o).v969489 A ≠ 0 := ((V.C o).w400542 A).v915263.2.1
  have w573381 := congrArg (aevalAeval ((V.C o).w940468 A) ((V.C o).w225255 A)) hUW
  rw [map_add, map_mul, map_mul, hP.aeval_eq_zero, zero_mul, zero_add, aevalAeval_C] at w573381
  refine ⟨(derivative ((V.C o).G A) ^ (s.w441915 - s.σ.w095456) * W ^ s.w441915) %ₘ (V.C o).G A, ?_⟩
  convert (V.C o).w612811 A
    (derivative ((V.C o).G A) ^ (s.w441915 - s.σ.w095456) * W ^ s.w441915) using 1
  have w462571 : (V.C o).v969489 A ^ s.w441915 =
      (V.C o).v969489 A ^ (s.w441915 - s.σ.w095456) * (V.C o).v969489 A ^ s.σ.w095456 := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [w433795.w739387, map_pow, ← w573381, div_eq_iff (pow_ne_zero _ hY), map_mul, map_pow, map_pow, mul_pow, w462571]
  ring

private theorem w573117 (A B : s.σ.Γ) :
    ∃ χ : V.v276569[X][Y], ∀ o, χ.map (mapRingHom (V.v080867 o)) = (V.C o).w791278 A B := by
  obtain ⟨G, w723505, hG⟩ := w714715 V A
  let L : w390194 Empty V.v276569 :=
    { G := G, π := Polynomial.X, b := 0, ρ := 1, w609053 := 1, D := 1, num := fun e => e.elim,
      wt := fun e => e.elim }
  have hL : L.w169095 s.σ.w095456 1 := ⟨w723505, ⟨coeff_X_one, natDegree_X_le⟩, mul_one 1⟩
  have hpr : (fun o => (V.C o).w167766 A B) ∈
      w179269 (fun o => (V.X o).F) V.J (fun o => (V.C o).w940468 A) fun o => (V.C o).w225255 A :=
    mul_mem (pow_mem (w255602 V A B 0) _) (v832059 V A B)
  exact w538825 (η := fun o => (V.C o).v761929 (.inl A)) w608628 one_pos hL
    (fun o => by
      show w309741 _ _ (G.map _)
      rw [hG]
      exact ((V.C o).w400542 A).w342427)
    (fun o => by
      show (V.C o).w940468 A = aeval _ (Polynomial.C (V.v080867 o 1) *
        (Polynomial.X.map (V.v080867 o) - Polynomial.C (V.v080867 o 0)))
      simp)
    hpr (fun o => (V.C o).w933101 A B)

private theorem w632665 {M : ℕ} (hM : M ≠ 0) (m n : V.v276569[X]) (hm : ∀ o, w829881 M (m.map (V.v080867 o)))
    (hc : ∀ o, IsCoprime (m.map (V.v080867 o)) (n.map (V.v080867 o))) :
    ∃ a : V.v276569[X], ∀ o, (a.map (V.v080867 o)).degree < (m.map (V.v080867 o)).degree ∧
      m.map (V.v080867 o) ∣ 1 - a.map (V.v080867 o) * n.map (V.v080867 o) := by
  have w258830 : m.natDegree ≤ M := w314732.w364123.v951357 fun o => (hm o).2
  obtain ⟨p, q, -, hq, hpq⟩ := exists_mul_add_mul_eq_C_resultant m n w258830 le_rfl (Or.inl hM)
  have hr0 : ∀ o, (resultant m n M n.natDegree).1 o ≠ 0 := fun o => by
    have e1 : (resultant m n M n.natDegree).1 o =
        resultant (m.map (V.v080867 o)) (n.map (V.v080867 o)) M n.natDegree := by
      rw [resultant_map_map]
      rfl
    rw [e1]
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (natDegree_map_le (f := V.v080867 o) (p := n))
    rw [hj, resultant_add_right_deg _ _ _ _ _ le_rfl, (hm o).1, one_pow, one_mul, ← (hm o).v416253]
    exact resultant_ne_zero _ _ (hc o)
  let w344810 : V.v276569 := ⟨fun o => ((resultant m n M n.natDegree).1 o)⁻¹,
    w314732.v400669 (resultant m n M n.natDegree).2⟩
  refine ⟨Polynomial.C w344810 * q, fun o => ⟨?_, ?_⟩⟩
  · rw [degree_eq_natDegree (hm o).v730958.ne_zero, (hm o).v416253,
      Polynomial.map_mul, map_C]
    rw [← smul_eq_C_mul]
    exact (degree_smul_le _ _).trans_lt (degree_map_le.trans_lt hq)
  · have h1 := congrArg (Polynomial.map (V.v080867 o)) hpq
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C] at h1
    have w227885 : Polynomial.C (V.v080867 o w344810) * Polynomial.C (V.v080867 o (resultant m n M n.natDegree)) = 1 := by
      rw [← map_mul]
      simp [w344810, hr0 o]
    refine ⟨Polynomial.C (V.v080867 o w344810) * p.map (V.v080867 o), ?_⟩
    rw [Polynomial.map_mul, map_C]
    linear_combination (-Polynomial.C (V.v080867 o w344810)) * h1 - w227885

end w936449

theorem w936449.w317938 (V : w936449 s d Ω) (A B : s.σ.Γ)
    (hm : ∀ o, w829881 (s.σ.w095456 * s.σ.w095456) ((V.C o).w778860 A B))
    (hc : ∀ o, IsCoprime ((V.C o).w778860 A B) ((V.C o).w739387 A)) :
    ∃ P : w001041 V.v276569, ∀ o, (V.C o).w542772 A B (P.w560990 (V.v080867 o)) := by
  classical
  obtain ⟨G, w723505, hG⟩ := w714715 V A
  choose w856897 w815254 w604439 using fun o => (V.C o).w260778 A B 1
  choose w982008 w070265 w313178 using fun o => (V.C o).w260778 A B 0
  obtain ⟨num, hnum⟩ := v768555 V A (mul_mem (w255602 V A B 1) (v832059 V A A)) w815254
  obtain ⟨den, hden⟩ := v768555 V A (mul_mem (w255602 V A B 0) (v832059 V A A)) w070265
  have w821411 : ∀ o, (V.C o).w169129 A (num.map (mapRingHom (V.v080867 o)))
      ((V.C o).w975593 A B 1 * (V.C o).v969489 A) := fun o => by rw [hnum]; exact w815254 o
  have w115381 : ∀ o, (V.C o).w169129 A (den.map (mapRingHom (V.v080867 o)))
      ((V.C o).w975593 A B 0 * (V.C o).v969489 A) := fun o => by rw [hden]; exact w070265 o
  set w523663 : V.v276569[X] := w650994 s.σ.w095456 G ^ s.w441915 with hnB
  have hn : ∀ o, w523663.map (V.v080867 o) = (V.C o).w739387 A ^ s.w441915 := fun o => by
    rw [hnB, Polynomial.map_pow, ← w274582, hG]
  obtain ⟨l, hl⟩ := w314732.w928793 w523663 fun o => by
    rw [hn]
    exact pow_ne_zero _ ((V.C o).w154907 A)
  choose w396723 w291740 using w550460 V A
  obtain ⟨pc, hpc⟩ := v768555 V A (w179269.v863220 (w713358 V A w523663)
    (pow_mem (v832059 V A A) _)) (N := w396723) fun o => by
      rw [hn]
      exact w291740 o
  obtain ⟨χ, w003328⟩ := w573117 V A B
  let lc : V.v276569 := ⟨fun o => (((χ.coeff 0).coeff (s.σ.w095456 * s.σ.w095456)).1 o)⁻¹,
    w314732.v400669 ((χ.coeff 0).coeff _).2⟩
  have hlc : ∀ o, V.v080867 o lc = (V.C o).w829919 A B := fun o => by
    simp only [lc, w314732.w297772, w433795.w829919, ← w003328 o, coeff_map, coe_mapRingHom]
  have hpn : ∀ o, (Polynomial.C lc * χ.coeff 0).map (V.v080867 o) = (V.C o).w778860 A B := fun o => by
    rw [Polynomial.map_mul, map_C, hlc, w433795.w778860, ← w003328 o, coeff_map, coe_mapRingHom]
  have w101782 : ∀ o, (V.C o).w829919 A B ≠ 0 := fun o => by
    have h1 := (hm o).1
    rw [w433795.w778860, coeff_C_mul] at h1
    exact left_ne_zero_of_mul_eq_one h1
  choose w247045 w226332 using fun o => (V.C o).w294530 A B (w821411 o) (w115381 o) (w101782 o)
  have hw : (fun o => aeval ((V.C o).w940468 A)
      ((w523663 * (Polynomial.C lc * χ.coeff 0) ^ s.w441915).map (V.v080867 o)) /
      aevalAeval ((V.C o).w940468 A) ((V.C o).w225255 A) (w134753 ((V.C o).G A)
        (den.map (mapRingHom (V.v080867 o))) (num.map (mapRingHom (V.v080867 o))))) ∈
      w179269 (fun o => (V.X o).F) V.J (fun o => (V.C o).w940468 A) fun o => (V.C o).w225255 A := by
    refine w179269.v863220 (w713358 V A _) ?_
    convert w179269.v132512 (F := fun o => (V.X o).F) (H := V.J) (x := fun o => (V.C o).w940468 A)
      (y := fun o => (V.C o).w225255 A) (w134753 G den num) using 1
    funext o
    rw [w576631, ← w206193, hG]
  obtain ⟨w127315, hwc⟩ := v768555 V A hw (N := w247045) fun o => by
    rw [Polynomial.map_mul, hn, Polynomial.map_pow, hpn]
    exact w226332 o
  have hmo : ∀ o, w829881 (s.σ.w095456 * s.σ.w095456 * s.w441915)
      (((Polynomial.C lc * χ.coeff 0) ^ s.w441915).map (V.v080867 o)) := fun o => by
    rw [Polynomial.map_pow, hpn]
    refine w597581 ((hm o).v730958.pow _) ?_
    rw [(hm o).v730958.natDegree_pow, (hm o).v416253]
    ring
  obtain ⟨a, ha⟩ := w632665 V (by have := w608628 (s := s); unfold w119141.w441915; positivity)
    _ w523663 hmo fun o => by
      rw [Polynomial.map_pow, hpn, hn]
      exact (hc o).pow
  refine ⟨⟨num, den, pc, w127315, w523663, l, w523663.natDegree, a, χ, lc⟩, fun o => ?_⟩
  refine ⟨w821411 o, w115381 o, hn o, hl.map _, ?_, w003328 o, hlc o, ?_, ?_, ?_⟩
  · show (V.C o).w169129 A (pc.map _) (aeval _ (w523663.map (V.v080867 o)) / _)
    rw [hpc, hn]
    exact w291740 o
  · show (V.C o).w169129 A (w127315.map _) _
    rw [hwc, w001041.w740430]
    convert w226332 o using 2
    · show aeval _ (w523663.map (V.v080867 o) * ((Polynomial.C lc * χ.coeff 0).map (V.v080867 o)) ^ s.w441915) = _
      rw [hn, hpn]
    · rfl
  · rw [w001041.w740430, ← Polynomial.map_pow]
    exact (ha o).1
  · rw [w001041.w740430, ← Polynomial.map_pow]
    exact (ha o).2

end w439130.w250134
