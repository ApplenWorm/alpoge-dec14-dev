module
public import P.M84485
public import P.M24525
public import P.M80595
public import P.M54223
public import P.M85636
public import P.M67467
public import P.M57647

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open w439130.V.w618655
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {G : ℕ → ℕ} {hT : w177396} {s : w119141} {d b : ℕ} {Ω : Type}

private theorem w613003 (hG : w767388 G) {x k : ℕ} (hk : k ≤ 5) (hx : x ≤ w126701^[k] G ((w126701^[5] G)^[1] b)) :
    x ≤ w126701^[6] G b :=
  hG.w219179 (by norm_num) (hG.w970934 hk hx)

private theorem w957415 {R : Type} [CommRing R] (ν : v100803 R) (hG : w767388 G) {k : ℕ} (hk : k ≤ 5) {q : R[X]}
    (hq : ν.v185148.size q ≤ w126701^[k] G ((w126701^[5] G)^[1] b)) : ∀ z ∈ w270035 q, ν.size z ≤ w126701^[6] G b := by
  rintro _ ⟨i, rfl⟩
  exact hG.w219179 (by norm_num) (ν.w940624 (hG.w812168 5) (hG.w970934 hk hq) i)

private theorem w456496 {R : Type} [CommRing R] (ν : v100803 R) (hG : w767388 G) {k : ℕ} (hk : k ≤ 5)
    {q : R[X][Y]} (hq : ν.w284285.size q ≤ w126701^[k] G ((w126701^[5] G)^[1] b)) :
    ∀ z ∈ w344380 q, ν.size z ≤ w126701^[6] G b := by
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact hG.w219179 (by norm_num)
    (ν.w940624 (hG.w812168 5) (ν.v185148.w940624 (hG.w812168 5) (hG.w970934 hk hq) j) i)

theorem w084521.w841495.w848259 (hG : w767388 G) (hs : s.w841495 b) (hd : d ≤ b)
    {V : w084521 hT s d Ω} (hV : V.w841495 b) {t : w201712 s V.v276569}
    (ht : ∀ o, (V.C o).w200862 (V.f o) (t.w560990 (V.v080867 o)))
    (hU : ∀ o, (w438057 (V.X o).F (V.J o)).size (V.v080867 o t.U) ≤ b) (A B : s.σ.Γ)
    (hAB : ∀ o, ∃ l ∉ (V.X o).S, (V.C o).pair l = (A, B)) :
    ∃ P : w001041 V.v276569, ∀ o, (P.w560990 (V.v080867 o)).w776169 (t.w560990 (V.v080867 o)) A B s.w441915 ∧
      (∀ l ∉ (V.X o).S, (V.C o).pair l = (A, B) → FinitePlace.mk l (V.v080867 o t.U) ≤ 1 →
        ∀ z ∈ (P.w560990 (V.v080867 o)).v135461 (t.w560990 (V.v080867 o)) A s.w441915, FinitePlace.mk l z ≤ 1) ∧
      (P.w560990 (V.v080867 o)).w841495 (w900740 _) (w126701^[6] G b) ∧
      ∀ z ∈ (P.w560990 (V.v080867 o)).v135461 (t.w560990 (V.v080867 o)) A s.w441915,
        (w438057 (V.X o).F (V.J o)).size z ≤ w126701^[6] G b := by
  have key : ∀ o, w829881 (s.σ.w095456 * s.σ.w095456) ((V.C o).w778860 A B) ∧
      IsCoprime ((V.C o).w778860 A B) ((V.C o).w739387 A) := by
    intro o
    obtain ⟨l, hl, hp⟩ := hAB o
    have h := (V.C o).w421145 (V.admissible o) hl
    rw [hp] at h
    obtain ⟨m, n, -, hmn, hm, hn⟩ := h.coprime
    refine ⟨h.monic, ?_⟩
    rw [← Polynomial.isCoprime_map (algebraMap (V.X o).F (V.X o).v911682), ← hm, ← hn]
    obtain ⟨u, v, huv⟩ := hmn
    exact ⟨u.map _, v.map _, by rw [← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, huv,
      Polynomial.map_one]⟩
  obtain ⟨P, hP⟩ := V.w317938 A B (fun o => (key o).1) (fun o => (key o).2)
  obtain ⟨w, hw, w721472⟩ := w314732.w125758 P.n fun o => (hP o).nonzero.v915263
  let P' : w001041 V.v276569 := { P with w517729 := w, w144115 := P.n.natDegree }
  have hcan : ∀ o, (V.C o).w542772 A B (P'.w560990 (V.v080867 o)) := fun o =>
    ⟨(hP o).num, (hP o).den, (hP o).n_eq, hw.map _, (hP o).polar, (hP o).eqn, (hP o).lcInv, (hP o).wronskian,
      (hP o).degree_lt, (hP o).w096180⟩
  have hb : b ≤ (w126701^[5] G)^[1] b := (hG.w812168 5).w016201 1 b
  have hs' : s.w841495 ((w126701^[5] G)^[1] b) := hs.mono hb
  have w740289 : ∀ o, (V.C o).v452669 (V.J o) ((w126701^[5] G)^[1] b) := fun o => by
    rw [Function.iterate_one]
    exact w936449.w841495.v607845 hG hs hd hV.w290048 o
  have hn : ∀ o, (w438057 (V.X o).F (V.J o)).v185148.size (P'.w560990 (V.v080867 o)).n ≤ w126701^[6] G b := fun o =>
    w613003 hG (k := 1) (by norm_num) (w433795.v452669.w020216 hG hs' (w740289 o) (hcan o))
  have hnd : P.n.natDegree ≤ w126701^[6] G b := w314732.w364123.v951357 fun o =>
    ((w438057 (V.X o).F (V.J o)).w199580 _).trans (hn o)
  refine ⟨P', fun o => ⟨w433795.w542772.w380616 (hcan o) (ht o) (key o).1, fun l hl hp hU' z hz => ?_,
    ?_, fun z hz => ?_⟩⟩
  · have hf : ∀ i, V.f o i ∈ (V.X o).v922057 l hl i.1.1 := fun i => by
      rw [← (V.C o).w916566 (V.admissible o) hl hT]
      exact w979426.v888220.1 ((V.reduced o i.1).mem i.2) l
    have hc : (V.C o).w542772 ((V.C o).pair l).1 ((V.C o).pair l).2 (P'.w560990 (V.v080867 o)) := by
      rw [hp]
      exact hcan o
    have hle := w433795.w542772.v815630 (V.admissible o) hl hc (ht o) hf hU'
    rw [hp] at hle
    exact hle z hz
  · set ν := w438057 (V.X o).F (V.J o)
    refine ⟨(w627672 ν _).trans
        (w613003 hG (by norm_num) (w433795.v452669.w086484 hG (w740289 o) (hcan o))),
      (w627672 ν _).trans
        (w613003 hG (by norm_num) (w433795.v452669.w672143 hG (w740289 o) (hcan o))),
      (w627672 ν _).trans
        (w613003 hG (by norm_num) (w433795.v452669.w241585 hG hs' (w740289 o) (hcan o))),
      (w627672 ν _).trans
        (w613003 hG (by norm_num) (w433795.v452669.w577012 hG hs' (w740289 o) (hcan o))),
      (w724157 ν _).trans (hn o), ?_, hnd,
      (w724157 ν _).trans
        (w613003 hG (by norm_num) (w433795.v452669.w991352 hG hs' (w740289 o) (hcan o) (key o).1.v730958)),
      (w627672 ν _).trans
        (w613003 hG (by norm_num) (w433795.v452669.w590820 hG hs' (w740289 o) (hcan o))),
      w947602 _⟩
    rw [w153303]
    exact natDegree_map_le.trans (w721472.trans hnd)
  · set ν := w438057 (V.X o).F (V.J o)
    simp only [w001041.v135461, Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion] at hz
    rcases hz with rfl | ((((((((hz | hz) | hz) | hz) | hz) | hz) | hz) | hz) | ⟨i, hz⟩)
    · exact hG.w150563 6 (hU o)
    · rw [(ht o).w399135 A] at hz
      exact w456496 ν hG (k := 0) (by norm_num) (hG.w150563 0 ((w740289 o).w399135 A)) z hz
    · exact w456496 ν hG (by norm_num) (w433795.v452669.w086484 hG (w740289 o) (hcan o)) z hz
    · exact w456496 ν hG (by norm_num) (w433795.v452669.w672143 hG (w740289 o) (hcan o)) z hz
    · exact w456496 ν hG (by norm_num)
        (w433795.v452669.w241585 hG hs' (w740289 o) (hcan o)) z hz
    · exact w456496 ν hG (by norm_num)
        (w433795.v452669.w577012 hG hs' (w740289 o) (hcan o)) z hz
    · exact w957415 ν hG (k := 1) (by norm_num) (w433795.v452669.w020216 hG hs' (w740289 o) (hcan o)) z hz
    · exact w957415 ν hG (by norm_num)
        (w433795.v452669.w991352 hG hs' (w740289 o) (hcan o) (key o).1.v730958) z hz
    · exact w957415 ν hG (by norm_num)
        (w433795.v452669.w305308 hG hs' (w740289 o) (hcan o)) z hz
    · exact w456496 ν hG (by norm_num) (w433795.v452669.w978489 hG hs' (w740289 o) (ht o)
        (fun a => (hV.basis o a).mono hb) A i) z hz

end w439130.w250134
