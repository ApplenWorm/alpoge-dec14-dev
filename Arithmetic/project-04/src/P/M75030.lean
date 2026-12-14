import P.M17190

noncomputable section

open Filter

namespace w439130.w705092.v262492

private lemma w816447 {G G' : Type*} [AddCommGroup G] [AddCommGroup G'] (g : G →+ G')
    (n : ℕ) (f : ℕ → G) : (fwdDiff 1)^[n] (fun k => g (f k)) = fun k => g ((fwdDiff 1)^[n] f k) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    funext k
    simp [fwdDiff, map_sub]

private lemma w083081 (n : ℕ) (f g : ℕ → ℝ) (m : ℕ) :
    (fwdDiff 1)^[n] (fun k => f k - g k) m = (fwdDiff 1)^[n] f m - (fwdDiff 1)^[n] g m := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    rw [show (fwdDiff 1 fun k => f k - g k) = fun k => fwdDiff 1 f k - fwdDiff 1 g k from
      funext fun k => by simp only [fwdDiff]; ring]

variable {n : ℕ} {X : Type} {U : w166840 X (n + 1)}

private lemma w104175 (hl : w726479) {φ : X → ℝ} {b : ℝ}
    (h : ∀ᶠ L in v094498 n, (U.v532100 L).v838020 φ = b) : U.w789529 φ = b := by
  have := (hl n).1
  have hs : {b' | ∀ᶠ L in v094498 n, (U.v532100 L).v838020 φ = b'} = {b} := by
    ext b'
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h'
      obtain ⟨L, hL, hL'⟩ := (h.and h').exists
      exact hL'.symm.trans hL
    · rintro rfl
      exact h
  unfold w166840.w789529
  rw [hs, csSup_singleton]

variable [TopologicalSpace X]

private lemma w031629 (hl : v602443) (hc : w624524) (hU : U.w169128) {B : X → ℝ}
    (hB : U.w026923 B) : ∀ᶠ L in v094498 n, ∀ m : ℕ, 1 ≤ m →
      (fwdDiff 1)^[n] (fun k : ℕ => (dim (U.v179057 (B + (k : ℝ) • U.α)) : ℝ)) m =
        m * U.v957260 + (U.v532100 L).v838020 B + (U.v532100 L).w236986 := by
  filter_upwards [(hl.line n).2.2.2.2.2 X U hU, hc.w474804 n X U B hU hB] with L hL hG m hm
  obtain ⟨w217862, w795580, -, -, w559697, -⟩ := hL
  have h := congrFun (w816447 (Int.castAddHom ℝ) n
    (fun k : ℕ => (dim (U.v179057 (B + (k : ℝ) • U.α)) : ℤ))) m
  simp only [Int.coe_castAddHom, Int.cast_natCast] at h
  rw [h, hG m hm, Int.cast_natCast, hc.w263489 X (U.v532100 L) B m w217862 (w559697 B hB) hm, w795580]

private lemma w181598 (hl : v602443) (hU : U.w169128) :
    ∀ᶠ L in v094498 n, (U.v532100 L).v838020 0 = 0 := by
  filter_upwards [(hl.line n).2.2.2.2.2 X U hU] with L hL
  have h := ((hl.degree X (U.v532100 L) hL.1).2.2.2.2 0 (Submodule.zero_mem _)).2.1 0
  simpa using h

private lemma w609691 (hl : v602443) (hc : w624524) (hU : U.w169128) {φ : X → ℝ}
    (hφ : U.w021741 φ) : ∃ b : ℝ, ∀ᶠ L in v094498 n, (U.v532100 L).v838020 φ = b := by
  induction hφ using Submodule.span_induction with
  | mem B hB =>
    have h0 := w031629 hl hc hU ((hl.w998366 (n + 1) X U hU).2.2.2.2.2.1)
    refine ⟨(fwdDiff 1)^[n] (fun k : ℕ => (dim (U.v179057 (B + (k : ℝ) • U.α)) : ℝ)) 1 -
      (fwdDiff 1)^[n] (fun k : ℕ => (dim (U.v179057 ((0 : X → ℝ) + (k : ℝ) • U.α)) : ℝ)) 1, ?_⟩
    filter_upwards [w031629 hl hc hU hB, h0, w181598 hl hU] with L h1 h2 h3
    rw [h1 1 le_rfl, h2 1 le_rfl, h3]
    ring
  | zero => exact ⟨0, w181598 hl hU⟩
  | add φ ψ hφ hψ w701972 w267484 =>
    obtain ⟨b, hb⟩ := w701972
    obtain ⟨b', hb'⟩ := w267484
    refine ⟨b + b', ?_⟩
    filter_upwards [hb, hb', (hl.line n).2.2.2.2.2 X U hU] with L h1 h2 hL
    obtain ⟨w217862, -, -, -, -, w123776, -⟩ := hL
    rw [(((hl.degree X (U.v532100 L) w217862).2.2.2.2 φ (w123776 φ hφ)).2.2.1 ψ (w123776 ψ hψ)).1, h1, h2]
  | smul a φ hφ ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨a * b, ?_⟩
    filter_upwards [hb, (hl.line n).2.2.2.2.2 X U hU] with L h1 hL
    obtain ⟨w217862, -, -, -, -, w123776, -⟩ := hL
    rw [((hl.degree X (U.v532100 L) w217862).2.2.2.2 φ (w123776 φ hφ)).2.1 a, h1]

theorem w489870 : w123428 := by
  intro hl hc hd n X _ U hU
  have := (hl.line n).1
  have key : ∀ φ, U.w021741 φ → ∀ᶠ L in v094498 n, (U.v532100 L).v838020 φ = U.w789529 φ := fun φ hφ => by
    obtain ⟨b, hb⟩ := w609691 hl hc hU hφ
    rwa [w104175 hl.line hb]
  have w750111 := (hl.line n).2.2.2.2.2 X U hU
  refine ⟨fun φ hφ => ⟨key φ hφ, fun a => ?_, fun ψ hψ => ?_⟩, fun B hB => ⟨?_, ?_, ?_⟩⟩
  · apply w104175 hl.line
    filter_upwards [key φ hφ, w750111] with L h1 hL
    obtain ⟨w217862, -, -, -, -, w123776, -⟩ := hL
    rw [((hl.degree X (U.v532100 L) w217862).2.2.2.2 φ (w123776 φ hφ)).2.1 a, h1]
  · apply w104175 hl.line
    filter_upwards [key φ hφ, key ψ hψ, w750111] with L h1 h2 hL
    obtain ⟨w217862, -, -, -, -, w123776, -⟩ := hL
    rw [(((hl.degree X (U.v532100 L) w217862).2.2.2.2 φ (w123776 φ hφ)).2.2.1 ψ (w123776 ψ hψ)).1, h1, h2]
  · obtain ⟨L, h1, hL⟩ := ((key B (Submodule.subset_span hB)).and w750111).exists
    obtain ⟨w217862, -, -, -, w559697, -⟩ := hL
    rw [← h1]
    exact (hl.degree X (U.v532100 L) w217862).2.2.2.1 B (w559697 B hB)
  · obtain ⟨L, h1⟩ := (w031629 hl hc hU hB).exists
    exact ((hd n _).1 U.v957260 ((U.v532100 L).v838020 B + (U.v532100 L).w236986) fun m hm => by
      rw [h1 m hm, add_assoc]).1
  · have h0 := w031629 hl hc hU ((hl.w998366 (n + 1) X U hU).2.2.2.2.2.1)
    obtain ⟨L, h1, h2, h3, h4⟩ := ((w031629 hl hc hU hB).and
      (h0.and ((w181598 hl hU).and (key B (Submodule.subset_span hB))))).exists
    simp only [zero_add] at h2
    have h := ((hd n (fun m : ℕ => (dim (U.v179057 (B + (m : ℝ) • U.α)) : ℝ) - dim (U.v179057 ((m : ℝ) • U.α)))).1 0
      (U.w789529 B) fun m hm => by
        rw [w083081, h1 m hm, h2 m hm, h3, h4]
        ring).2 rfl
    exact h

end w439130.w705092.v262492
