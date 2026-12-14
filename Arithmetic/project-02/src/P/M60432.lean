module
public import P.M31982
public import P.M80595
public import P.M39248

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open w439130.V.w618655
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {G : ℕ → ℕ} {hT : w177396} {s : w119141} {d b : ℕ} {Ω : Type} {V : w084521 hT s d Ω}
  {pivot : Fin (w406514 s.σ.g 4)} {A : ℕ} {c δ : ℝ} {Λ : Set (w559672 s)} {o : Ω}
  {h : w785510 V pivot A c δ o} {D : w189896 s Λ (V.X o).F}

private theorem w758864 {α K : Type*} [Fintype α] [DecidableEq α] [Field K] {N B : Matrix α α K}
    (hN : N * B = 1) : N = B.det⁻¹ • B.adjugate := by
  rw [← Matrix.inv_eq_left_inv hN, Matrix.inv_def, Ring.inverse_eq_inv']

private theorem w559672.w638249 {R : Type} [CommRing R] (ν : v100803 R) (hG : w767388 G) (t : w559672 s)
    {w775520 : w962455 s.σ.g → R} {w389306 : R} (ht : ∀ i, ν.size (w775520 i) ≤ b) (hq : ν.size w389306 ≤ b) (hA : A ≤ b)
    (c : w852238 s.σ.g) : ν.size (t.v563462 A w775520 w389306 c) ≤ G^[1] b := by
  rcases c with i | _ | _
  · exact ν.w634057 hG (ν.w634057 hG (hG.up (i := 0) (ht i) (Nat.zero_le 1)) (ν.v049081 hG (i := 0) hq hA)) (ν.v207317 hG)
  · exact ν.w634057 hG (ν.v207317 hG) (ν.v827238 hG)
  · exact ν.v207317 hG

theorem w785510.w012522.v022012 (hG : w767388 G) (hs : s.w841495 b) (hd : d ≤ b) (hV : V.w841495 b) (hA : A ≤ b)
    (hc : c ≤ b) (hD : h.w012522 D) (hΛ : h.w351979 = Λ) :
    D.classes.w841495 (w900740 _) (w126701^[7] G b) ∧
      (∀ f, ∀ z ∈ D.v135461 (w559672.v022429 Λ A pivot) f,
        (w438057 (V.X o).F (V.J o)).size z ≤ w126701^[7] G b) ∧
      ∀ f, (w438057 (V.X o).F (V.J o)).size (D.v490912 (w559672.v022429 Λ A pivot) f) ≤ w126701^[7] G b := by
  classical
  set ν := w438057 (V.X o).F (V.J o)
  have hinv : ∀ x : (V.X o).F, ν.size x⁻¹ = ν.size x := fun x => w190876 x
  have w277847 : c * V.J o ≤ b * max 1 (V.J o) := by
    have w513829 : 1 ≤ V.J o := (V.X o).w985024.trans (V.size_le o)
    rw [max_eq_right w513829]
    exact mul_le_mul_of_nonneg_right hc (by linarith)
  have hq : ν.size (h.q : (V.X o).F) ≤ b := w122874 (h.w141350.trans w277847)
  have hU : ν.size (h.U : (V.X o).F) ≤ b := w122874 (h.w417486.trans w277847)
  have w781514 : ν.size (h.q : (V.X o).F)⁻¹ ≤ b := (hinv _).trans_le hq
  have w890153 : ∀ l c, ν.size (h.v563462 l c) ≤ G^[1] b := fun l =>
    l.w638249 ν hG (fun i => (hinv _).trans_le (w165395.mpr ((h.w687456 i).trans w277847))) w781514 hA
  have hε : ∀ f, (w559672.v022429 Λ A pivot).ε f ≤ G^[1] b := fun f =>
    ((w559672.v022429 Λ A pivot).w421817 f).trans hG.v207317
  have hH : w767388 (w126701^[6] G) := hG.w812168 6
  have up : ∀ {x n l : ℕ}, n ≤ 10 ^ 9 → x ≤ G^[n] b → 1 ≤ l → x ≤ w126701^[l] G b := fun hn hx hl =>
    hG.w775925 (k := 1) (by rw [Function.iterate_one]; exact hG.w033403 hn hx) hl
  have w417284 : G^[1] b ≤ (w126701^[6] G)^[1] b := by
    rw [Function.iterate_one (f := w126701^[6] G)]
    exact up (n := 1) (by norm_num) le_rfl (by norm_num)
  have low : ∀ {x n : ℕ}, n ≤ 10 ^ 9 → x ≤ G^[n] b → x ≤ w126701^[7] G b := fun hn hx => up hn hx (by norm_num)
  have top : ∀ {x n : ℕ}, n ≤ 10 ^ 9 → x ≤ (w126701^[6] G)^[n] b → x ≤ w126701^[7] G b := fun hn hx =>
    hG.w219179 hn hx
  have w434411 : ∀ f η, (D.classes.table f η).w841495 ν ((w126701^[6] G)^[2] b) := fun f η => by
    have hb : b ≤ (w126701^[6] G)^[1] b := hH.w016201 1 b
    have := w084521.w841495.v513519 hG (hs.mono hb) (hd.trans hb) (hV.mono hb) o η
      (fun c => (w890153 f.1 c).trans w417284) (hD.table f η)
    exact ⟨fun c => hG.w970934 le_rfl (this.eqn c), fun γ => hG.w970934 le_rfl (this.trace γ)⟩
  refine ⟨⟨fun _ _ => w947602 _, fun f η => (w434411 f η).v838020.mono (top (n := 2) (by norm_num) le_rfl)⟩,
    fun f z hz => ?_, fun f => ?_⟩
  · simp only [w189896.v135461, w950109.v135461, w130153.v716576, w344380, w270035, Set.mem_union,
      Set.mem_insert_iff, Set.mem_iUnion, Set.mem_range] at hz
    rcases hz with ((rfl | ⟨η, -, (⟨c', w842588, rfl⟩ | ⟨γ, k, rfl⟩)⟩) | ⟨a, rfl⟩) | ⟨j, rfl⟩
    · rw [hD.w389306]
      exact low (n := 2) (by norm_num) (ν.v049081 hG (hG.up (i := 0) w781514 (Nat.zero_le 1)) (hε f))
    · exact top (n := 4) (by norm_num) (ν.w940624 hH (ν.v185148.w940624 hH ((w434411 f η).eqn c') _) _)
    · exact top (n := 3) (by norm_num) (ν.w940624 hH ((w434411 f η).trace γ) _)
    · rw [hD.θ]
      have ht : ν.size (h.t ⟨v413650.v715385 s.σ.g s.σ.two_le, a⟩) ≤ b :=
        w165395.mpr ((h.w687456 _).trans w277847)
      exact low (n := 4) (by norm_num) (ν.w634057 hG (ν.v904578 hG (hG.up (i := 0) ht (by norm_num))
        (ν.v049081 hG (hG.up (i := 0) w781514 (by norm_num)) (hG.v764192 (i := 0) (by norm_num)))) (ν.v207317 hG))
    · obtain ⟨N, hN⟩ : ∃ N, N * (V.C o).w205987 (V.f o) f.1 (h.v563462 f.1) = 1 := by
        rcases (hΛ.symm ▸ f.2 : f.1 ∈ h.w351979) with ⟨l, hl⟩ | ⟨v, w573381⟩
        · obtain ⟨N, hN, -⟩ := (h.w409131 l).inverse
          exact ⟨N, by rw [← hl]; exact hN⟩
        · obtain ⟨N, hN, -⟩ := (h.w517418 v).inverse
          exact ⟨N, by rw [← w573381]; exact hN⟩
      rw [hD.M f N hN j, w758864 hN, Matrix.smul_apply, smul_eq_mul]
      have hB : ∀ l a, ν.size ((V.C o).w205987 (V.f o) f.1 (h.v563462 f.1) l a) ≤ (w126701^[6] G)^[7] b := by
        intro l a
        rw [w433795.w205987, Matrix.of_apply, ← (hD.table f (f.1.line l)).trace]
        exact hH.up (ν.w940624 hH ((w434411 f _).trace _) _) (by norm_num)
      have hcard : Nat.card (Fin (w406514 s.σ.g 4)) ≤ (w126701^[6] G)^[7] b :=
        hH.w623132 (w953198 hH (hH.v558824 3 hs.model.w236986) (hH.v764192 (i := 1) (by norm_num)))
      have w347197 := ν.v904578 hH (by rw [hinv]; exact ν.v743440 hH hcard hB) (ν.w375322 hH hcard hB pivot j)
      have he : f.1.v495401 ≤ 1 := (w559672.v022429 Λ A pivot).w421817 f
      have w062544 := ν.v904578 hH (hH.v558824 12 hU)
        (ν.v049081 hH (hH.v558824 11 hq) (hH.v764192 (x := 8 * f.1.v495401) (i := 9) (by omega)))
      exact top (n := 15) (by norm_num) (ν.v904578 hH (ν.v904578 hH w062544 (hH.up ((w890153 _ _).trans w417284) (by norm_num)))
        (hH.up w347197 (by norm_num)))
  · rw [w189896.v490912, hD.w622650, hD.w389306]
    exact low (n := 3) (by norm_num) (ν.v904578 hG (hG.up (i := 0) ((hinv _).trans_le hU) (by norm_num))
      (ν.v049081 hG (hG.up (i := 0) w781514 (Nat.zero_le 1)) (hε f)))

end w439130.w250134
