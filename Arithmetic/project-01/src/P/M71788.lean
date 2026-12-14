import P.M17918
import P.M89655
import P.M79864

set_option autoImplicit false
noncomputable section
namespace w675311.C
open MvPolynomial w419881 w419881.w688233 w419881.w351627 w341306.w618655.w935852 w675311.E
attribute [local irreducible] w568591 w107962 w721095 w128994 w478210 v251885 w231743 w939442 w536605 w309431 w193074 w418122 w063846 w568236 v838904

theorem w032538 : w202431 → w940665 → w849825 → w530796 → w119500 w954975 := by
  intro o gt ce bi Γ D k hs hN hn hd ha hb he hT hk hG hy hg E hE
  have K : w032377 := o.tow806945.tow032377
  have y := w616670 K hN
  have s1 : w417231 Γ fun z => (D z).s + 1 := w317951 K hs (w220534 1)
  have n1 : w417231 Γ fun z => (D z).n + 1 := w317951 K hn (w220534 1)
  have hc : w417231 Γ fun z => (D z).N - ((D z).n + 1) := w588168 K hN n1
  have w737277 := w616670 K s1
  have w568198 := w616670 K hT
  have a1 := w464246 K (w968726 K (w220534 1) ha) (w968726 K n1 hN)
  have sz := (o.w282105.1 Γ _ w568198).1 (fun z => (D z).y) hy
  have m := v653153 K Γ fun z => Fin ((D z).s + 1)
  have q := fun Z b w512847 hb => (o.w282105.1 (Γ.w899098 fun z => Fin ((D z).s + 1)) _ (w864074 K m y)).2 Z (fun z => (D z.1).G z.2) b w512847 hG hb
  have a2 := w379053 K w737277 (q (fun _ => Set.univ) (fun z => (D z.1).d) (w255218.w974364 K _) (w408590 K m hd :)).2.2.1
  have a3 := w590838.w664957 K hk (Φ := fun z e => w568591 ((D z).N - ((D z).n + 1)) (D z).d e (D z).G) fun Δ σ c e w681963 =>
    (o.w230339 Δ _ (w864074 K c w737277) (fun b => (D (σ b)).N) (fun b => (D (σ b)).G) (w408590 K c hN :) (w255218.w076372 K c (G := fun z => (D z).G) hG :)
      (fun b => (D (σ b)).N - ((D (σ b)).n + 1)) (fun b => (D (σ b)).d) e (w408590 K c hc :) (w408590 K c hd :) w681963).1
  have g := gt Γ _ w737277 (fun z => (D z).N) (fun z => (D z).G) hN hG (fun z => (D z).n) (fun z => (D z).d) fun z => (D z).a
  have w560602 := (g k hn hd ha hk).1
  have w531508 := (g (fun z => (D z).e) hn hd ha he).2
  have w142267 := w379053 K w737277 (q (fun z => w536605 (D z.1).y) (fun z => (D z.1).e)
    (pS K m (S := fun z => {u : Unit → ℂ | u () ∈ w536605 (D z).y}) sz :) (w408590 K m he :)).2.1
  have sg := (o.w076596.2 Γ _ w737277 (fun z => (D z).N) (fun z => (D z).G) hN hG).2 _ hc
  have w014643 := w597710 K w737277 (w917920 K (w354098 K w737277 hc) (w354098 K y hc))
  have a7 := w465623 K y (Φ := fun z l => v251885 (w536605 (D z).y) (D z).e (w939442 ((D z).N - ((D z).n + 1)) (D z).G) (X l ^ (D z).e)) fun Δ σ c l hl => by
    have p := o.w076596.1 Δ _ (w864074 K c y)
    have x := p.1 l hl
    exact o.w282105.2.1 Δ _ (w864074 K c w014643) (fun b => (D (σ b)).N) (fun b => w939442 ((D (σ b)).N - ((D (σ b)).n + 1)) (D (σ b)).G) (w408590 K c hN :)
      (w255218.w076372 K c (G := fun z => w939442 ((D z).N - ((D z).n + 1)) (D z).G) sg :) (fun b => w536605 (D (σ b)).y) (fun b => (D (σ b)).e)
      (fun b => X (l b) ^ (D (σ b)).e) (pS K c (S := fun z => {u : Unit → ℂ | u () ∈ w536605 (D z).y}) sz :) (w408590 K c he :)
      ((p.2.2.1 _ _ x x).2.2.2.1 (fun b => (D (σ b)).e) (w408590 K c he :))
  have w955566 := w106960 K hk (Φ := fun z p => ∃ τ : Fin p → ℂ, w128994 (E z) (k z) (D z).y τ ∧ w478210 (D z).n (k z) (D z).G (D z).y τ)
    fun Δ σ c p hp => w139685 K (w616670 K hp) (Φ := fun b τ => w128994 (E (σ b)) (k (σ b)) (D (σ b)).y τ ∧
      w478210 (D (σ b)).n (k (σ b)) (D (σ b)).G (D (σ b)).y τ) fun Θ ρ c' τ hτ => by
      have u := v879687 K c c'
      have v := w119351 K u (x := fun z => (D z).y) hy
      have p' := w408590 K c' hp
      exact w464246 K (ce Θ _ (w864074 K u w568198) (fun b => E (σ (ρ b))) (fun b => k (σ (ρ b))) (fun b => p (ρ b)) (fun b => (D (σ (ρ b))).y) τ (w408590 K u hE :)
        (w408590 K u hk :) p' v hτ) (bi Θ (fun b => D (σ (ρ b))) (fun b => k (σ (ρ b))) (w408590 K u hs :) (w408590 K u hN :) (w408590 K u hn :) (w408590 K u hd :)
        (w408590 K u ha :) (w408590 K u hb :) (w408590 K u he :) (w408590 K u hT :) (w408590 K u hk :) (w255218.w076372 K u (G := fun z => (D z).G) hG :) v
        (w119351 K u (x := fun z (w : Fin (D z).N × Fin (D z).N) => (D z).g w.1 w.2) hg :) (fun b => p (ρ b)) τ p' hτ)
  exact v694194 (v825352 K a1 (v825352 K a2 (v825352 K a3 (v825352 K w560602 (v825352 K w531508 (v825352 K (w464246 K w142267 a7) w955566)))))) fun _ => Iff.rfl
end w675311.C
