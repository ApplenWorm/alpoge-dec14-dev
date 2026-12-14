import P.M17084

open w439130.V.w052580

namespace w439130.w633140

def w219377 : Prop := w683542 → w991952 → v342224 → w534333

def w961128 : Prop := w683542 → w745540 → w991952 → w568348

def w286548 : Prop := v342224 → v259126

def w615453 : Prop := w683542 → w991952 → v834387 → w264127

def w703136 : Prop := w534333 → w951122

def w276716 : Prop := w629893 → w824050 → w615998 → w534333 → v259126 → v684367 → v687446 → w264127 →
    w951122 → w447817

def w891841 : Prop := v329938 → w363542 → w806029

def w304553 : Prop := v329938 → v887503

def w515936 : Prop := v329938 → w077118

def w392514 : Prop := v329938 → v887503 → w543340

def w939529 : Prop := v834387 → Order

def w083057 : Prop := v342224 → w168388

def w351919 : Prop := v342224 → w568348 → w806029 → v120403 → w543340 → Order → w168388 →
    w984868

def w789314 : Prop := w965553 → v342224 → v887503 → w651519 → w542570

def w206660 : Prop := w965553 → w527164 → w951984

def w504711 : Prop := w629893 → w615998 → v687446 → w917984

def w752187 : Prop := w615998 → w447817 → w984868 → w143029 → w542570 → w951984 → w953299

def w592751 : Prop := v329938 → w965553 → w447817 → w077118 → w984868 → w542570 →
    w951984 → w953299 → w828675

def w160415 : Prop := w629893 → w925924 → w824050 → w077118 → w542570 → w951984 →
    w917984 → w953299 → w828675 → w952401

def w425467 : Prop := v329938 → v342224 → w955095

def w378464 : Prop := w925924 → w146929 → v114827

def w199860 : Prop := w806029 → w103460 → w146929 → w554016

def w650787 : Prop := w824050 → v114827 → w554016 → w714669 → w905395

def w016450 : Prop := w905395 → v745445 → w436504 → w147506

def w190835 : Prop := w828675 → w953299 → w905395 → v745445 → w436504 → w762615 →
    w730886

def w868163 : Prop := w828675 → w953299 → w862248

structure w771794 : Prop where
  w164342 : w629893
  w715147 : w683542
  parameters : w925924
  generate : w363542
  w410771 : w991952
  w073519 : w745540
  w526540 : w965553
  differentials : v329938

structure w836271 : Prop where
  trdeg : w824050
  centre : w615998
  discrete : v342224
  w110700 : w219377
  w044104 : w961128
  finiteSupport : w286548
  restriction : v684367
  refine : v687446
  dependent : v834387
  w410111 : w615453
  w508267 : w703136
  w221963 : w276716
  w817967 : w891841
  expand : v120403
  chain : w304553
  w546738 : w515936
  w385246 : w392514
  order : w939529
  w281641 : w083057
  w631139 : w351919
  w345302 : w143029
  w973454 : w651519
  w929751 : w789314
  w036329 : w527164
  baseField : w206660
  w440313 : w504711
  w361512 : w752187
  w341147 : w592751
  w904099 : w160415
  w836192 : w425467
  w365408 : w103460
  w553900 : w146929
  simple : w378464
  w515972 : w199860
  definition : w714669
  w132747 : w650787
  constants : v745445
  w144373 : w436504
  w308922 : w762615
  w031708 : w807813
  transfer : v518328
  w599523 : w016450
  w326043 : w190835
  w209948 : w868163

theorem w711536 (h : w925924) {L K : Type} [Field L] [CharZero L] [Field K] [Algebra L K]
    {X : v827334 L K} {n : ℕ} (hn : w502629 L K n) (hX : v316879 X) :
    w466639 (w546665.empty X) n :=
  ⟨hn, hX, fun j => j.elim0, fun b q hq => (h L K X n b q hn hX hq).elim fun z hz =>
    ⟨z, fun j => j.elim0, hz, fun j => j.elim0, fun j => j.elim0⟩⟩

theorem w675736 {L K F : Type} [Field L] [Field K] [Algebra L K] [Field F] [Algebra F L] (X : v827334 L K) :
    {y : Fin (X.M + 1) → F | w653730 (w546665.empty X) ∅ y} =
      {y | w405265 X (algebraMap F L ∘ y)} :=
  Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, fun j => j.elim0, fun j => j.elim0, fun _ _ j => j.elim0⟩⟩

theorem w559193 (F : Type) [Field F] [NumberField F] : (⊤ : IntermediateField ℚ F).FG :=
  IntermediateField.fg_of_noetherian ⊤

theorem w333453 (i : w771794) (s : w836271) : w436947 ∧ w494061 ∧ w951534 ∧ w621581 ∧
    w730886 ∧ w828675 ∧ w952401 ∧ w862248 ∧ w955095 ∧ w953299 := by
  have trdeg : w824050 := s.trdeg
  have centre : w615998 := s.centre
  have discrete : v342224 := s.discrete
  have w110700 : w534333 := s.w110700 i.w715147 i.w410771 discrete
  have w044104 : w568348 := s.w044104 i.w715147 i.w073519 i.w410771
  have finiteSupport : v259126 := s.finiteSupport discrete
  have restriction : v684367 := s.restriction
  have refine : v687446 := s.refine
  have dependent : v834387 := s.dependent
  have w410111 : w264127 := s.w410111 i.w715147 i.w410771 dependent
  have w508267 : w951122 := s.w508267 w110700
  have w221963 : w447817 := s.w221963 i.w164342 trdeg centre w110700 finiteSupport restriction refine w410111
    w508267
  have w817967 : w806029 := s.w817967 i.differentials i.generate
  have expand : v120403 := s.expand
  have chain : v887503 := s.chain i.differentials
  have w546738 : w077118 := s.w546738 i.differentials
  have w385246 : w543340 := s.w385246 i.differentials chain
  have order : Order := s.order dependent
  have w281641 : w168388 := s.w281641 discrete
  have w631139 : w984868 := s.w631139 discrete w044104 w817967 expand w385246 order
    w281641
  have w345302 : w143029 := s.w345302
  have w973454 : w651519 := s.w973454
  have w929751 : w542570 := s.w929751 i.w526540 discrete chain w973454
  have w036329 : w527164 := s.w036329
  have baseField : w951984 := s.baseField i.w526540 w036329
  have w440313 : w917984 := s.w440313 i.w164342 centre refine
  have w361512 : w953299 := s.w361512 centre w221963 w631139 w345302 w929751 baseField
  have w341147 : w828675 := s.w341147 i.differentials i.w526540 w221963 w546738 w631139
    w929751 baseField w361512
  have w904099 : w952401 := s.w904099 i.w164342 i.parameters trdeg w546738
    w929751 baseField w440313 w361512 w341147
  have w836192 : w955095 := s.w836192 i.differentials discrete
  have w365408 : w103460 := s.w365408
  have w553900 : w146929 := s.w553900
  have simple : v114827 := s.simple i.parameters w553900
  have w515972 : w554016 := s.w515972 w817967 w365408 w553900
  have definition : w714669 := s.definition
  have w132747 : w905395 := s.w132747 trdeg simple w515972 definition
  have constants : v745445 := s.constants
  have w144373 : w436504 := s.w144373
  have w308922 : w762615 := s.w308922
  have w031708 : w807813 := s.w031708
  have transfer : v518328 := s.transfer
  have w599523 : w147506 := s.w599523 w132747 constants w144373
  have w326043 : w730886 := s.w326043 w341147 w361512 w132747 constants w144373 w308922
  have w209948 : w862248 := s.w209948 w341147 w361512
  have w324889 : w621581 := by
    intro L K _ _ _ _ X Δ n E Y hΔ hE
    obtain ⟨-, p, -, hp, -⟩ := id hE
    obtain ⟨-, h₃⟩ := w341147 L K X Δ n hΔ
    obtain ⟨m, τ, f, hf⟩ := (h₃ E p ⟨Y⟩ hp).1 hE
    obtain ⟨G, g, hG, w937673, hfin⟩ :=
      w599523 L K X Δ p m E Y τ f hΔ.2.1 hp ((w361512 L K X Δ n p m _ _ hΔ).1 hf)
    refine ⟨G, g, hG, w937673, fun F _ _ _ S => ?_, hfin⟩
    obtain ⟨T, -, hT⟩ := w308922 F S
    exact (hfin F T (w559193 F)).subset fun Q ⟨hQ, y, hy, w879846⟩ => ⟨hQ, y, hT L K X Δ y hy, w879846⟩
  have dense : w951534 := by
    intro L K _ _ _ _ X Δ n hΔ
    constructor
    · intro F _ _ _ S hd E _ hE
      obtain ⟨⟨Y⟩, p, hp0, hp, -⟩ := id hE
      obtain ⟨G, g, hG, w937673, hfin, -⟩ := w324889 L K X Δ n E Y hΔ hE
      exact w031708 L K X E Y p g G F _ hp0 hp hG w937673 (hfin F S) hd
    · intro F _ _ _ T hF hd E _ hE
      obtain ⟨⟨Y⟩, p, hp0, hp, -⟩ := id hE
      obtain ⟨G, g, hG, w937673, -, hfin⟩ := w324889 L K X Δ n E Y hΔ hE
      exact w031708 L K X E Y p g G F _ hp0 hp hG w937673 (hfin F T hF) hd
  refine ⟨?_, ?_, dense, w324889, w326043, w341147, w904099, w209948, w836192, w361512⟩
  · intro L K _ _ _ _ X F _ _ _ hF hd E hc hE
    obtain ⟨X', hX', -⟩ := i.w164342 L K X
    obtain ⟨n, hn⟩ := trdeg L K ⟨X⟩
    obtain ⟨F', hF', hd'⟩ := transfer L K X X' F hF hd
    rw [← w675736] at hd'
    exact (dense L K X' _ n (w711536 i.parameters hn hX')).2 F' ∅ hF' hd' E hc (w440313 L K X' E hE)
  · intro L K _ _ _ _ X E Y hX hE
    obtain ⟨n, hn⟩ := trdeg L K ⟨X⟩
    obtain ⟨G, g, hG, w937673, -, hfin⟩ :=
      w324889 L K X _ n E Y (w711536 i.parameters hn hX) (w440313 L K X E hE)
    exact ⟨G, g, hG, w937673, fun F _ _ _ hF => w675736 (F := F) X ▸ hfin F ∅ hF⟩

end w439130.w633140
