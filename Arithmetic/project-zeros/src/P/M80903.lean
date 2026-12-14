module

public import P.M51188
public import P.M26220
import P.M20194
import P.M12300
import P.M64423
import P.M49581
import P.M07097
import P.M07785
import P.M69642
import P.M98400
import P.M94734
import P.M52114
import P.M89781
import P.M88122
import P.M00188
import P.M99878

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w707085

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017}

open Classical in
theorem w484110 {A : v746865} {d : v622112 A} (hA : d.w339979 2000) (ω : v052466) {S δ : ℝ}
    (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1)
    {k : ℕ} (w858857 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (w557112 : ∀ v, (w858857 v).det = 1)
    (hap : Pairwise fun v v' => w858857 v 0 0 * w858857 v' 0 1 - w858857 v 0 1 * w858857 v' 0 0 ≠ 0) {Hn : ℕ}
    (hH : ∀ v, v232916 (w858857 v) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, w858857 v 0 0 * p.1 + w858857 v 0 1 * p.2 ≠ 0)
    (w691000 : 1 ≤ Hn) (w463900 : Real.log Hn ≤ S) {w954871 : Fin k → A.M.F} {R : ℕ}
    (hint : ∀ v, w904492.w327685 (w954871 v) R) (hfin : ∀ v, A.w152852 (w954871 v)) (hρ : (k : ℝ) * R ≤ S)
    (hB : ∑ v, d.D (w954871 v) ≤ S) (hΛ : S ^ 20 ≤ ω.Λ) :
    A.w152852 ((w348812 w858857 w557112 hap w954871 R hint).v892529 (v385319 p)) ∧
      w032032 ((w348812 w858857 w557112 hap w954871 R hint).v892529 (v385319 p)) ((k : ℝ) * R) ∧
      ((w348812 w858857 w557112 hap w954871 R hint).v892529 (v385319 p)).v463997 = ∑ v, (w954871 v).v463997 ∧
      d.D ((w348812 w858857 w557112 hap w954871 R hint).v892529 (v385319 p)) ≤ ∑ v, d.D (w954871 v) + ((k : ℝ) * R) ^ 2 * ht p +
        2000 * ((k : ℝ) * R) ^ 2 * Real.log (2 * Hn * k * R) ∧
      ω.w953472 δ fun P => ∀ nd : Fin k → OnePoint (w637941 P), Function.Injective nd →
        (∀ v, w377981 (w858857 v) (w904492.v749107 (nd v)) = 0) → ∀ s : OnePoint (w637941 P), s ∉ Set.range nd →
        (w904492.v749107 s).1 * (p.2 : w637941 P) = (w904492.v749107 s).2 * (p.1 : w637941 P) → ∀ z : OnePoint (w637941 P) → (A.res P).M.F,
          dist (A.w420401 P ((w348812 w858857 w557112 hap w954871 R hint).v892529 (v385319 p)).w219048)
              (w926984 (P : ℕ) (Finset.univ.image nd) z s) ≤
            ∑ v, dist (A.w420401 P (w954871 v)) (z (nd v)) + δ + |∑ v, (z (nd v)).v463997| := by
  classical
  obtain ⟨u₀, u₁, huv⟩ := id hp
  have w859421 : ∀ (K : Type) [Field K], (p.1 : K) ≠ 0 ∨ (p.2 : K) ≠ 0 := by
    intro K _
    by_contra hc
    push_neg at hc
    have h1 : ((u₀ * p.1 + u₁ * p.2 : ℤ) : K) = 0 := by push_cast; rw [hc.1, hc.2]; ring
    rw [huv] at h1
    simp at h1
  set E : v746865.w494126 A k := w952030 w858857 w557112 hap w954871 R hint hfin Hn hH with hE
  have hFE : (w348812 w858857 w557112 hap w954871 R hint).v892529 (v385319 p) = E.v892529 (v385319 p) := rfl
  rw [hFE]
  have w626213 : E.w932892 (v385319 p) := w192740 w557112 hap hp hoff w954871 R hint
  set F := E.v892529 (v385319 p) with hF
  have w181890 : (E.w492462 : ℝ) = k * R := w101984 w858857 w557112 hap w954871 R hint
  have w556232 : (0 : ℝ) < Hn := by exact_mod_cast w691000
  have w124809 : (1 : ℝ) ≤ Hn := by exact_mod_cast w691000
  have w835017 : (0 : ℝ) ≤ E.w492462 := Nat.cast_nonneg _
  have w158041 : (E.w492462 : ℝ) ≤ S := by rw [w181890]; exact hρ
  have w634891 : ∑ v, d.D (E.z v) ≤ S := hB
  refine ⟨v746865.w893040 E.tov999155 hfin (v385319 p), ?_, w668174.w818702 E w626213, ?_, ?_⟩
  · have h := Lift.w165265 (w668174.w093978 E w626213)
    rw [w181890] at h
    exact h
  · refine (hA.w688688 E p hp w626213).trans (le_of_eq ?_)
    have e2 : (E.H : ℝ) = Hn := rfl
    have w694113 : (∑ v, d.D (E.z v)) = ∑ v, d.D (w954871 v) := rfl
    rw [w181890, e2, w694113]
    ring_nf
  obtain ⟨w336717, w182489, w385363, w602152⟩ := hA.goodReduction E
  have hS0 : 0 < S := by linarith
  have w522544 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  set X : ℝ := 2 * E.w492462 * (∑ v, d.D (E.z v) + 2000 * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462)) with hX
  have w356625 : X ≤ 2 * S * (S + 6000 * S ^ 3) := by
    have w138262 : Real.log (2 * E.H * E.w492462) ≤ 3 * S := by
      rcases eq_or_lt_of_le w835017 with h0 | h0
      · rw [← h0]; simp; linarith
      · have h2 : Real.log (2 * E.H * E.w492462) = Real.log 2 + Real.log E.H + Real.log E.w492462 := by
          have w152520 : (0 : ℝ) < E.H := w556232
          rw [Real.log_mul (by positivity) h0.ne', Real.log_mul (by norm_num) w152520.ne']
        have h3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
        have h4 : Real.log E.w492462 ≤ E.w492462 - 1 := Real.log_le_sub_one_of_pos h0
        have h5 : Real.log (E.H : ℝ) ≤ S := w463900
        linarith
    have w823810 : 0 ≤ Real.log (2 * E.H * E.w492462) := by
      rcases eq_or_lt_of_le w835017 with h0 | h0
      · rw [← h0]; simp
      · apply Real.log_nonneg
        have h1 : (1 : ℝ) ≤ E.w492462 := by
          have : 0 < E.w492462 := by exact_mod_cast h0
          exact_mod_cast this
        have h2 : (1 : ℝ) ≤ E.H := w124809
        nlinarith
    have w660186 : ∑ v, d.D (E.z v) + 2000 * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462) ≤ S + 6000 * S ^ 3 := by
      have h1 : (E.w492462 : ℝ) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ w835017 w158041 2
      have h2 : (E.w492462 : ℝ) ^ 2 * Real.log (2 * E.H * E.w492462) ≤ S ^ 2 * (3 * S) :=
        mul_le_mul h1 w138262 w823810 (sq_nonneg _)
      have h3 : S ^ 2 * (3 * S) = 3 * S ^ 3 := by ring
      linarith only [w634891, h2, h3]
    calc X = 2 * E.w492462 * (∑ v, d.D (E.z v) + 2000 * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462)) := rfl
      _ ≤ 2 * E.w492462 * (S + 6000 * S ^ 3) := mul_le_mul_of_nonneg_left w660186 (by positivity)
      _ ≤ 2 * S * (S + 6000 * S ^ 3) := by gcongr
  let f : Nat.Primes → ℝ := fun P => 16 * E.w492462 * w336717 P / δ ^ 2
  have w029106 : ∀ P, 0 ≤ f P := fun P => by have := w182489 P; positivity
  have w654999 : ∑ P ∈ ω.S, f P * Real.log P ≤ 16 * E.w492462 * X / δ ^ 2 := by
    calc ∑ P ∈ ω.S, f P * Real.log P = 16 * E.w492462 / δ ^ 2 * ∑ P ∈ ω.S, w336717 P * Real.log P := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun P _ => ?_
          simp only [f]
          ring
      _ ≤ 16 * E.w492462 / δ ^ 2 * X := mul_le_mul_of_nonneg_left (w385363 ω.S) (by positivity)
      _ = 16 * E.w492462 * X / δ ^ 2 := by ring
  refine v052466.w953472.mono ω (v052466.w965994 ω f w029106 (K := 1) one_pos w654999)
    (w566799 hS hδ w835017 w158041 w356625 hΛ) ?_
  intro P _ hfP nd hinj hnd s hs w721173 z
  have w228461 : 4 * (E.w492462 : ℝ) * w336717 P < (δ / 2) ^ 2 := by
    have h1 : 16 * (E.w492462 : ℝ) * w336717 P < δ ^ 2 := by
      have := hfP
      simp only [f] at this
      rwa [div_lt_one (by positivity)] at this
    have h2 : (δ / 2) ^ 2 = δ ^ 2 / 4 := by ring
    rw [h2]
    linarith only [h1]
  have w908846 : ∀ v, ((w858857 v 0 0 : ℤ) : w637941 P) ≠ 0 ∨ ((w858857 v 0 1 : ℤ) : w637941 P) ≠ 0 := by
    intro v
    by_contra hc
    push_neg at hc
    have h1 := congrArg (fun x : ℤ => (x : w637941 P)) ((Matrix.det_fin_two (w858857 v)).symm.trans (w557112 v))
    simp [hc.1, hc.2] at h1
  obtain ⟨c, hc0, hcs⟩ := w788650 (w859421 (w637941 P)) w721173
  have w613515 : ∀ v, w377981 (w858857 v) ((p.1 : w637941 P), (p.2 : w637941 P)) ≠ 0 := by
    intro v h0
    apply hs
    refine ⟨v, w917966 (w908846 v) (hnd v) ?_⟩
    rw [hcs]
    simp only [w377981, Prod.smul_mk, smul_eq_mul] at h0 ⊢
    linear_combination c * h0
  have w078872 : Pairwise fun v v' => ¬ ((P : ℕ) : ℤ) ∣ w858857 v 0 0 * w858857 v' 0 1 - w858857 v 0 1 * w858857 v' 0 0 := by
    intro v v' hvw hdvd
    apply hvw
    apply hinj
    have hm : ((w858857 v 0 0 * w858857 v' 0 1 - w858857 v 0 1 * w858857 v' 0 0 : ℤ) : w637941 P) = 0 :=
      (CharP.intCast_eq_zero_iff (w637941 P) P _).2 hdvd
    push_cast at hm
    apply w917966 (w908846 v) (hnd v)
    have hw := hnd v'
    simp only [w377981] at hw
    rcases w908846 v' with ha | hb
    · apply mul_left_cancel₀ ha
      linear_combination ((w858857 v 0 0 : ℤ) : w637941 P) * hw - (w904492.v749107 (nd v')).2 * hm
    · apply mul_left_cancel₀ hb
      linear_combination (w904492.v749107 (nd v')).1 * hm + ((w858857 v 0 1 : ℤ) : w637941 P) * hw
  obtain ⟨E', w745764⟩ := E.w492455 P w078872
  have w535388 : E'.w932892 ((p.1 : w637941 P), (p.2 : w637941 P)) := by
    refine ⟨?_, fun v => ?_⟩
    · intro h0
      simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
      rcases w859421 (w637941 P) with h | h
      · exact h h0.1
      · exact h h0.2
    · have hg' : ∀ v, E'.g v = w837720 (w637941 P) (w858857 v) := w745764.1
      have := w613515 v
      simpa [w904492.v999155.v957874, hg' v, w837720, w377981] using this
  have w088329 : dist (A.w420401 P F) (E'.v892529 ((p.1 : w637941 P), (p.2 : w637941 P))) < δ / 2 := by
    have h := (w602152 P E' w745764).2 p w535388
    have h0 := dist_nonneg (x := A.w420401 P F) (y := E'.v892529 ((p.1 : w637941 P), (p.2 : w637941 P)))
    nlinarith only [h, h0, w228461, w522544]
  let z' : OnePoint (w637941 P) → (A.res P).M.F := fun u =>
    if h : ∃ v, nd v = u then A.w420401 P (w954871 h.choose) else 0
  have hz' : ∀ v, z' (nd v) = A.w420401 P (w954871 v) := by
    intro v
    have h : ∃ v', nd v' = nd v := ⟨v, rfl⟩
    simp only [z', dif_pos h]
    rw [hinj h.choose_spec]
  have w837062 : w926984 (P : ℕ) (Finset.univ.image nd) z' s = E'.v892529 ((p.1 : w637941 P), (p.2 : w637941 P)) := by
    have hg' : ∀ v, E'.g v = w837720 (w637941 P) (w858857 v) := w745764.1
    rw [w986345 (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (s := s) E' nd
      (fun u => by simp) (fun v => ?_) (fun v => ?_)]
    · rw [hcs, w017031 E' _ hc0, w515373 E' w535388]
    · have := hnd v
      simpa [w904492.v999155.v957874, hg' v, w837720, w377981] using this
    · rw [w745764.2.1 v, hz' v]
      rfl
  have w141339 : v296260 ((A.res P).M.Sub Unit) = 1 := v155653.w136977 (A.res P)
  have hGH : dist (A.w420401 P F) (w926984 (P : ℕ) (Finset.univ.image nd) z s) ≤
      δ / 2 + ∑ v, dist (A.w420401 P (w954871 v)) (z (nd v)) := by
    calc dist (A.w420401 P F) (w926984 (P : ℕ) (Finset.univ.image nd) z s)
        ≤ dist (A.w420401 P F) (w926984 (P : ℕ) (Finset.univ.image nd) z' s) +
          dist (w926984 (P : ℕ) (Finset.univ.image nd) z' s) (w926984 (P : ℕ) (Finset.univ.image nd) z s) :=
          dist_triangle _ _ _
      _ ≤ δ / 2 + ∑ u ∈ Finset.univ.image nd, dist (z' u) (z u) := by
          gcongr
          · rw [w837062]; exact w088329.le
          · exact w228926 (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (z' := z) (s := s)
      _ = δ / 2 + ∑ v, dist (A.w420401 P (w954871 v)) (z (nd v)) := by
          rw [Finset.sum_image (fun a _ b _ h => hinj h)]
          simp only [hz']
  have w342897 : (w926984 (P : ℕ) (Finset.univ.image nd) z s).v463997 = ∑ v, (z (nd v)).v463997 := by
    rw [w931324 (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z) (s := s),
      Finset.sum_image (fun a _ b _ h => hinj h)]
  have w829029 : dist (A.w420401 P F).w219048 (w926984 (P : ℕ) (Finset.univ.image nd) z s) ≤
      dist (A.w420401 P F) (w926984 (P : ℕ) (Finset.univ.image nd) z s) +
        |(w926984 (P : ℕ) (Finset.univ.image nd) z s).v463997| := by
    set G := A.w420401 P F
    set H := w926984 (P : ℕ) (Finset.univ.image nd) z s
    have h1 := w560912.w633724 w141339 G.w219048 H
    rw [w560912.w549154 w141339, w560912.w432460 w141339] at h1
    have h2 := w560912.w473092 w141339 G H
    have h3 := dist_nonneg (x := G.w219048) (y := H.w219048)
    have h4 := dist_nonneg (x := G.w219048) (y := H)
    have h5 := dist_nonneg (x := G) (y := H)
    have w911673 := abs_nonneg H.v463997
    have h7 := sq_abs H.v463997
    have hb2 : dist G.w219048 H.w219048 ^ 2 ≤ dist G H ^ 2 := by nlinarith only [h2, h3]
    have w158765 : dist G.w219048 H ^ 2 ≤ (dist G H + |H.v463997|) ^ 2 := by nlinarith only [h1, hb2, h7, h5, w911673]
    nlinarith only [w158765, h4, h5, w911673]
  calc dist (A.w420401 P F.w219048) (w926984 (P : ℕ) (Finset.univ.image nd) z s)
      = dist (A.w420401 P F).w219048 (w926984 (P : ℕ) (Finset.univ.image nd) z s) := by rw [Lift.w767305]
    _ ≤ dist (A.w420401 P F) (w926984 (P : ℕ) (Finset.univ.image nd) z s) +
        |(w926984 (P : ℕ) (Finset.univ.image nd) z s).v463997| := w829029
    _ ≤ δ / 2 + ∑ v, dist (A.w420401 P (w954871 v)) (z (nd v)) + |∑ v, (z (nd v)).v463997| := by
        rw [w342897] at *
        linarith
    _ ≤ ∑ v, dist (A.w420401 P (w954871 v)) (z (nd v)) + δ + |∑ v, (z (nd v)).v463997| := by linarith

theorem w199743 {x q : w.A.M.F} {A : ℕ} (hq : w032032 q (A : ℝ)) {e : ℝ}
    (h : dist x q ≤ e) : dist (w904492.w381057 A x) q ≤ e + 1 := by
  have hm : v296260 (w.A.M.Sub Unit) = 1 := w280452 w.A
  have h1 : dist (x.v311397 (A : ℝ≥0)) (w904492.w381057 A x) ≤ 1 := by
    have h1 := w560912.w756577 (δ := 1) (θ := 0) one_pos (x.v311397 (A : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have hq' : w032032 q ((A : ℝ≥0) : ℝ) := by simpa using hq
  have hc : q.v311397 (A : ℝ≥0) = q := w032032.w630759 hq'
  have h2 : dist (x.v311397 (A : ℝ≥0)) q ≤ dist x q := by
    calc dist (x.v311397 (A : ℝ≥0)) q = dist (x.v311397 (A : ℝ≥0)) (q.v311397 (A : ℝ≥0)) := by rw [hc]
      _ ≤ dist x q := by simpa using (w560912.w743507 (A : ℝ≥0)).dist_le_mul x q
  calc dist (w904492.w381057 A x) q ≤ dist (w904492.w381057 A x) (x.v311397 (A : ℝ≥0)) + dist (x.v311397 (A : ℝ≥0)) q :=
        dist_triangle _ _ _
    _ ≤ e + 1 := by rw [dist_comm (w904492.w381057 A x)]; linarith

end w920300.w707085
