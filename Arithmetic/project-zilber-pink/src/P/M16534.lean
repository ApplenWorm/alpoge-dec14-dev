import P.M17472
import P.M91548

set_option autoImplicit false
set_option linter.all false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w399838.w424436
open w581521 Matrix Module Complex w581521.L w581521.Top.U
open w581521.Lie (w290982 w296332 v200799 w041377 w464435 w725101 w832049 w059037)
open w581521.Top (w559729 w925012 v930451 w042895)
variable {F G : Sc} {R r : ℕ} {D : w063846} {E E' : w559729} {A : w290879 r}

theorem w935014 (mv : Lie.w042696) {n} {L : w148367 n} {J} (P : w290982 L J E A ⊤) (j : J ∈ w715738 L) (w738687 : w296332 E') (cm : w296332 E) (le : E' ≤ E)
    (hk : 3 ^ r * finrank ℚ E' ≤ finrank ℚ E) (F : P.v359527) (h : ∀ σ σ' : w509195, (∀ a ∈ E', σ a = σ' a) → P.μ σ = P.μ σ') :
    ∃ (J' : _) (P' : w290982 L J' E A ⊤), ∀ σ, w464435 A (P.μ σ) (P'.μ σ) ∧ ∀ ν, w464435 A (P.μ σ) ν → ∃ σ', P'.μ σ' = ν := by
  obtain ⟨f, hf⟩ : ∃ f : Fin (3 ^ r) → Fin r → ℤ, Set.Icc (-1) 1 ⊆ Set.range f :=
    ⟨fun i j => (finFunctionFinEquiv.symm i j).1 - 1, fun ν a => ⟨finFunctionFinEquiv fun j => ⟨(ν j + 1).toNat, by
      have : ν j ≤ 1 := a.2 j
      omega⟩, funext fun j => by
        have : -1 ≤ ν j := a.1 j
        simp only [Equiv.symm_apply_apply]; omega⟩⟩
  have := cm.1
  obtain ⟨t, t1, t2⟩ := w670872 (fun L c => (w810138.F.w094303 L c).1) le hk f
  obtain ⟨a, ha, a1⟩ := w738687.2.1
  have a0 : ∀ σ : ℂ ≃+* ℂ, (σ a).im ≠ 0 := fun σ e => a1 (conj_eq_iff_im.1
    (σ.injective ((w738687.2.2 σ a ha).2.trans (conj_eq_iff_im.2 e))))
  obtain ⟨J', b, P', F', e⟩ := w252789 mv P j cm F (le ha) a0 t t1
  have p : ∀ (σ : ℂ ≃+* ℂ) ν, 0 < (σ a).im → w464435 A (P.μ σ) ν → ∃ σ', P'.μ σ' = ν := fun σ ν s w => by
    obtain ⟨J₁, b₁, P₁, -, e₁⟩ := w252789 mv P j cm F (le ha) a0 (fun _ => ν) fun _ _ _ => rfl
    obtain ⟨i, rfl⟩ := hf ((e₁ σ).2 s w ▸ box P₁ (connectedComponentIn_subset _ _ b₁) σ)
    obtain ⟨σ', x, y⟩ := t2 σ i
    exact ⟨σ', ((e σ').2 (by rwa [x a ha]) (by rwa [h σ' σ x, y])).trans y⟩
  refine ⟨J', P', fun σ => ⟨(e σ).1, fun ν w => ?_⟩⟩
  rcases lt_or_gt_of_ne (a0 σ) with s | s
  · obtain ⟨σ', x⟩ := p (σ.trans starRingAut) (-ν) (neg_pos.2 s) (by
      rw [w369169.conj P σ _ fun _ _ => rfl]; exact w480778 w)
    exact ⟨σ'.trans starRingAut, by rw [w369169.conj P' σ' _ fun _ _ => rfl, x, neg_neg]⟩
  · exact p σ ν s w
theorem w723683 (s : w224615 D R) {J} (x : J ∈ w715738 D.L) (v : w734571 R J) : w224615 ⟨_, D.L, J, x⟩ R := w428210.2 ⟨(w428210.1 s).1, v⟩
theorem w061079 (s : W.v699051 D) : Lie.v114827 D.L := ⟨Nat.pos_of_ne_zero fun e => s.1 (funext fun i => (Fin.cast e i).elim0), s.2⟩
theorem sym (w939384 : w832049) {n} {L : w148367 n} {J} (P : w290982 L J E A ⊤) (y : ∀ σ, Lie.w301072 A (P.μ σ)) {σ} (z : P.μ σ ≠ 0)
    (w173738 : ¬ Lie.Ab A (Set.range P.μ)) : Aᵀ = A ∧ 2 ≤ r := by
  rcases (w939384 r A (Set.range P.μ) P.w133764.1 (Set.forall_mem_range.2 y) ⟨_, ⟨σ, rfl⟩, z⟩).resolve_left w173738 with h | h | h
  · exact (w062166 h (CartanMatrix.E_isSymm 6)).imp_right fun _ => by omega
  · exact (w062166 h (CartanMatrix.E_isSymm 7)).imp_right fun _ => by omega
  · exact ⟨(w062166 h.2 (CartanMatrix.D_isSymm r)).1, by omega⟩
section
variable (g : w265480 F)
include g
theorem w107732 (hc : w725101) (m0 : Lie.w042696) (ext : w745613 F) (mv : w042696 F) (P : w290982 D.L D.y₀ E' A ⊤) (s : w224615 D R) (p : w467740 R P) (f : v785579 R E)
    (w738687 : w296332 E') (cm : w296332 E) (le : E' ≤ E) (h : 3 ^ r * finrank ℚ E' ≤ finrank ℚ E) :
    ∃ (D' : w063846) (φ : Matrix (Fin D'.n) (Fin D.n) ℤ), v200799 D'.L D.L φ ∧ w925012 D D' (φ.map (Int.cast : ℤ → ℚ)) 0 ∧
      w042895 D' (LinearMap.range (φ.map (Int.cast : ℤ → ℚ)).mulVecLin) ∧ w224615 D' (F (F R)) ∧ w599178 (F (F R)) (φ.map (Int.cast : ℤ → ℚ)) ∧
      ∃ P' : w290982 D'.L D'.y₀ E A ⊤, P'.v359527 ∧ w467740 (F (F R)) P' ∧ ∀ σ, w464435 A (P.μ σ) (P'.μ σ) ∧ ∀ ν, w464435 A (P.μ σ) ν → ∃ σ', P'.μ σ' = ν := by
  obtain ⟨D₁, φ, s1, s2, a, b, c, Q, u, e, q⟩ := ext D E' r A P R s w738687 p E cm le f
  obtain ⟨J₀, P₀, y⟩ := w935014 m0 Q D₁.mem w738687 cm le h u fun σ σ' h => e ▸ neg_inj.1
    ((w369169.conj P σ (σ.trans starRingAut) fun _ _ => rfl).symm.trans (w369169.conj P σ' _ fun a b => congrArg star (h a b)))
  obtain ⟨J', x, P', v1, v2, v3, w490815⟩ := mv D₁ E r A Q _ s1 cm q u P₀.μ (fun σ => (y σ).1) (w369169.conj P₀)
  rw [e, ← v2] at y
  rw [w131990] at b
  refine ⟨⟨_, D₁.L, J', connectedComponentIn_subset _ _ x⟩, φ, a, w894284 hc (w185900 a) (v890289 a.1)
    (mem_connectedComponentIn D.mem) (b ▸ D₁.mem) (b ▸ x), ⟨w231498 (w185900 a), c.trans (Submodule.span_mono ?_)⟩,
    w723683 (w959608 (w389279 g _) s1) _ w490815, (s2.map (Int.castRingHom ℚ)).mono (w389279 g _), P', v1, v3, y⟩
  rintro _ ⟨ω, s, v, rfl⟩
  exact ⟨ω, s, _, ⟨v, rfl⟩, rfl⟩
theorem w002353 (w938532 : w252558 F) {m : ℕ} {B H : Fin m → w063846} {ρ : ∀ j, Matrix (Fin (B j).n) (Fin D.n) ℚ} {α : ∀ j, Matrix (Fin (H j).n) (Fin (B j).n) ℚ}
    (b : w524132 R) (l : m ≤ R) (h : ∀ j, D.Hom (B j) (ρ j)) (k : ∀ x, (∀ j, ρ j *ᵥ x = 0) → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ w729349 x = 0)
    (a : ∀ j, w925012 (B j) (H j) (α j) 0) (s : ∀ j, w224615 (H j) R ∧ (B j).n ≤ R ∧ w599178 R (α j) ∧ w599178 R (ρ j)) : ∃ D' ι π γ, w878712 D' H ι π ∧
      w224615 D' (F^[3] R) ∧ (∀ j, w599178 (F^[3] R) (π j) ∧ π j * γ = α j * ρ j) ∧ w925012 D D' γ 0 ∧ w599178 (F^[3] R) γ := by
  obtain ⟨D', ι, π, d, s1, s2⟩ := w938532 R m H b l fun j => (s j).1
  obtain ⟨γ, e, u⟩ := d.v569708 h k a
  simp only [mulVec_zero, Finset.sum_const_zero] at u
  refine ⟨D', ι, π, γ, d, w959608 (up g R 1 3) s1, fun j => ⟨w943200.mono (up g R 1 3) (s2 j).2, e j⟩, u, ?_⟩
  rw [← Matrix.one_mul γ, ← d.sum, Matrix.sum_mul]
  refine w073037 g (w244288 g b 2) (((Finset.card_fin m).trans_le l).trans (up g R 0 2)) fun j _ => ?_
  rw [Matrix.mul_assoc, e]
  exact w047662 g (w774495 g b) (((Fintype.card_fin _).trans_le (s j).1.2.1.1).trans (w389279 g R)) (s2 j).1
    (w047662 g b ((Fintype.card_fin _).trans_le (s j).2.1) (s j).2.2.1 (s j).2.2.2)
end

theorem w409519 (h : w961495 F G) (hc : w725101) (w939384 : w832049) (m0 : Lie.w042696) (pj : w785210 F) (w996693 : w243879 F) (w524655 : w763747 F) (mv : w042696 F) (ext : w745613 F) (w592866 : w417869 F)
    (dec : w493214 F) (w938532 : w252558 F) (w641148 : w710439 F) : w009005 G := fun D R s => by
  classical
  have g := h.1
  have b := w244288 g s.1
  obtain ⟨m, w222759, H, π, ι₀, a, -, k⟩ := dec D R s
  replace w222759 := fun j => (w222759.trans s.2.1.1).trans (up g R 0 j)
  have one : ∀ j, ∃ (B : w063846) (α : _) (E : _) (r : ℕ) (A : w290879 r) (Q : w290982 B.L B.y₀ E A ⊤), w925012 (H j) B α 0 ∧ w296332 E ∧
      (Aᵀ = A ∧ 2 ≤ r ∧ ∃ σ, Q.μ σ ≠ 0) ∧ w224615 B (F^[4] R) ∧ w599178 (F^[4] R) α ∧ w467740 (F^[4] R) Q := fun j => by
    obtain ⟨J, x, E, r, A, cm, P, y, p, v⟩ := w524655 _ _ (a j).1 (w061079 (a j).2.1)
    have x' := connectedComponentIn_subset _ _ x
    have w847787 : J ≠ 0 := fun z => (a j).2.1.1 (w084852 (D := ⟨_, _, J, x'⟩) hc z
      ((connectedComponentIn_eq x).le (mem_connectedComponentIn (H j).mem)))
    obtain ⟨σ, z⟩ := w653426 P x' w847787
    have e : w343542 1 *ᵥ J = J := by simp [w343542]
    have l : w925012 (H j) ⟨_, _, J, x'⟩ 1 0 := w894284 hc (fun x => by simp) (fun _ _ e => by simpa using e) x (e.symm ▸ x')
      (e.symm ▸ mem_connectedComponentIn x')
    have s1 := w723683 (w959608 (up g R 1 2) (a j).1) x' v
    by_cases c : Lie.Ab A (Set.range P.μ)
    · obtain ⟨B, α, c1, c2, w915672, r', w905775, P', -, w383179, w550517⟩ := w592866 ⟨_, _, J, x'⟩ E r A P _ s1 cm p w847787 c
      exact ⟨B, α, E, r', _, P', by simpa using w882122 l c1, cm, ⟨CartanMatrix.A_isSymm r', w905775, w383179⟩, w959608 (up g R 3 4) w915672, w943200.mono (up g R 3 4) c2,
        w550517.mono (up g R 3 4)⟩
    · exact ⟨⟨_, _, J, x'⟩, 1, E, r, A, P, l, cm, ⟨(sym w939384 P y z c).1, (sym w939384 P y z c).2, σ, z⟩, w959608 (up g R 2 4) s1, fun i k => by
        rw [one_apply]; split_ifs; exacts [w428646 (b 4), w060607.w031921 (w583709 (b 4))], p.mono (up g R 2 4)⟩
  choose B α E' r A Q l w738687 t s1 s2 w624511 using one
  obtain ⟨G₀, ι, ρ, γ, d, d1, d2, d3, w485701⟩ := w002353 g w938532 (b 4) (w222759 4) (fun j => (a j).2.2.2.2.1) k l fun j =>
    ⟨s1 j, (a j).1.2.1.1.trans (up g R 1 4), s2 j, w943200.mono (up g R 1 4) (a j).2.2.1⟩
  obtain ⟨p, pl, E, r1, r2, cm, f, sp, e⟩ := w641148 (F^[7] R) (Finset.univ.image E') _ (b 7) le_rfl fun E h => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
    exact ⟨w738687 j, (w624511 j).1.mono (up g R 4 7)⟩
  choose H' φ _ w087246 w105579 w358612 w862949 P' w343697 _ w330112 using fun j =>
    have t := e _ (Finset.mem_image_of_mem E' (Finset.mem_univ j))
    w107732 g hc m0 ext mv (Q j) (w959608 (up g R 4 8) (s1 j)) ((w624511 j).mono (up g R 4 8)) f (w738687 j) cm t.1 (le_trans (Nat.mul_le_mul_right _
      ((w027277 g (b 4) ((pj _ _ _ _ _ _ _ _ (w428210.1 (s1 j)).1 (mem_connectedComponentIn (B j).mem) (w738687 j) (w624511 j)).1.trans (s1 j).2.1.1)).trans
        (up g R 5 7))) t.2)
  obtain ⟨D', ι', ρ', β, c, c1, c2, w915672, w905775⟩ := w002353 g w938532 (b 10) (w222759 10) (fun j => (d.w942729 j).hom (d.w253539 j)) (fun x h y _ => by
    rw [w668922 d.sum (x := x) (y := 0) fun j => (h j).trans (mulVec_zero _).symm,
      show w729349 (0 : w295602 G₀.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]) w087246 fun j =>
    ⟨w358612 j, (s1 j).2.1.1.trans (up g R 4 10), w862949 j, w943200.mono (up g R 7 10) (d2 j).1⟩
  obtain ⟨q, w⟩ := c.pre cm fun j => by
    obtain ⟨t1, t2, σ, w823203⟩ := t j
    obtain ⟨σ', w748634⟩ := (w330112 j σ).2 _ w037500
    exact ⟨w988051 (P' j) cm ⟨w343697 j, t1, t2, σ', by rwa [w748634]⟩, fun _ σ ν w => (w330112 j σ).2 ν (w430956 (w330112 j σ).1 w)⟩
  refine ⟨D', _, 0, _, by simpa using w882122 d3 w915672, w488272.mono (h.v858917 R 14) ⟨(w893954 w905775).mono (up g R 13 14), c.v489398 (w231498 w915672.lie) w105579 ?_, E,
    D'.n.eq_zero_or_pos.elim (fun z => ⟨w959608 (up g R 13 14) c1, f.mono (up g R 8 14), q, w, fun j => (((q.P j).mem ⟨0, (q.P j).w133764.2⟩).1
      (funext fun i => (Fin.cast z i).elim0)).elim⟩) ((w996693 D' _ c1 ⟨E, q, w⟩).2.2.2 E q w), p, pl.trans (up g R 8 14), r1, r2,
      fun ν n1 w570428 f f1 f2 => sp ν n1 w570428 f f1 (f2.trans ((β.mulVecLin.finrank_range_le.trans_eq (finrank_fin_fun ℚ)).trans d1.2.1.1))⟩,
    w943200.mono (h.v858917 R 14) (w047662 g (b 13) (((Fintype.card_fin _).trans_le d1.2.1.1).trans (up g R 7 13)) w905775 (w943200.mono (up g R 7 13) w485701)),
    fun _ => w060607.w031921 ((w583709 s.1).trans (h.v858917 R 0)), fun y _ => ?_⟩
  · rintro j _ ⟨x, rfl⟩
    exact ⟨_, ⟨ι j *ᵥ x, rfl⟩, by rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, (c2 j).2, ← mulVec_mulVec, (d.w942729 j).v361912]⟩
  · rw [add_zero, w932100, ← mulVec_mulVec, LinearMap.range_eq_map, w211200]
    exact ⟨_, w889875, rfl⟩

theorem w975564 (h : w961495 F G) (l1 : w810138.v804937) (on : w174642.w242089) (hc : w725101) (c0 : Lie.w696546) (w939384 : w832049) (m0 : Lie.w042696) (pj : w785210 F) (w524655 : w763747 F)
    (w511153 : w696546 F) (mv : w042696 F) (ext : w745613 F) (w641148 : w710439 F) (w384715 : w356848 F) : w013910 G := by
  have g := h.1
  refine ⟨fun D R d s w597550 => ?_, fun D R d s ⟨_, _, ⟨c⟩⟩ => ?_⟩ <;> obtain ⟨J, x, E', r, A, w738687, P, y, p, v⟩ := w524655 D R d (w061079 s) <;>
    have x' := connectedComponentIn_subset _ _ x <;> have w379932 : D.X = v202846 D.L J := connectedComponentIn_eq x <;>
    have d1 := w723683 (w959608 (w389279 g R) d) x' v
  swap
  · obtain ⟨k, w456038, m, m1, c', c1, c2, w915672⟩ := w511153 ⟨_, _, J, x'⟩ E' r A P _ d1 w738687 p ((c0 _ _ _ x' _ _ _ P w738687).2 ⟨_, _, w584467 l1 on c x⟩)
    obtain ⟨τ, a, b⟩ := on k _ m _ J c' x' _ (w379932.le (mem_connectedComponentIn D.mem))
    have l := h.v858917 R 2
    exact ⟨k, w456038.trans l, m, m1.trans l, { c' with τ₀ := τ, mem := a.1, w040329 := (((l1 k).1 τ a.1).2.2.2.2 _).2 b.symm },
      fun i => w943200.mono l (c1 i), fun i => w943200.mono l (c2 i), w915672.mono l⟩
  have b := w244288 g d.1
  obtain ⟨w847787, w173738⟩ := not_or.1 fun h => w597550 (let ⟨g, m, ⟨c⟩⟩ := (c0 _ _ _ x' _ _ _ P w738687).1 h
    ⟨g, m, w584467 l1 on c (w379932.le (mem_connectedComponentIn D.mem))⟩)
  obtain ⟨σ, z⟩ := w653426 P x' w847787
  have t := sym w939384 P y z w173738
  obtain ⟨q, ql, E, p1, p2, cm, w864189, sp, e⟩ := w641148 (F R) {E'} _ (b 1) le_rfl (by simpa using ⟨w738687, p.1⟩)
  obtain ⟨le, e⟩ := e E' (Finset.mem_singleton_self _)
  have := w738687.1
  have w085608 : 0 < finrank ℚ E' := finrank_pos
  obtain ⟨D', φ, a, l, f, s1, s2, P', w338389, w624511, w⟩ := w107732 g hc m0 ext mv (D := ⟨_, _, J, x'⟩) P (w959608 (up g R 1 2) d1) (p.mono (up g R 1 2)) w864189 w738687 cm le
    (le_trans (Nat.mul_le_mul_right _ (w027277 g d.1 ((pj D _ _ _ _ _ _ P (w428210.1 d1).1 x w738687 p).1.trans d.2.1.1))) e)
  obtain ⟨σ', o⟩ := (w σ).2 _ w037500
  have i := v890289 a.1
  obtain ⟨y', t', m, ϱ, ψ, a', z', e', dt, -⟩ := w384715 D' _ ⟨fun h => z (funext fun i => by
      have := P'.w375690 σ' i
      rw [show v337716 D'.y₀ = 0 from funext fun k => Complex.ofReal_eq_zero.2 (congrFun h k), w059037, w611040, zero_mulVec, o] at this
      simpa using (smul_eq_zero.1 this.symm).resolve_right (w369169.v164908 P' σ' i)), (w598852 P' D'.mem).2⟩
    (w197515 P' D'.mem cm w338389 (((w583709 (b 1)).trans (Nat.le_mul_of_pos_right _ w085608)).trans e))
    ⟨s1, _, mem_connectedComponentIn D'.mem, E, r, A, P', cm, w338389, t.1, t.2, w624511⟩
  refine ⟨D', _, (w825663 D'.L ℤ).det.natAbs, le_trans (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (w309205 (w365017 g (b 7)
      (((Fintype.card_fin _).trans_le s1.2.1.1).trans (up g R 4 7)) (w122134 g (w428210.1 s1).1))))) (h.v858917 R 8),
    w488272.mono (h.v858917 R 4) ⟨w893954 s2, f, E, ⟨s1, w624511.1, w988051 P' cm ⟨w338389, t.1, t.2, σ', o ▸ z⟩, fun _ σ ν v => (w σ).2 ν (w430956 (w σ).1 v),
      fun _ => w624511⟩, q, ql.trans (up g R 2 4), p1, p2, fun ν n1 w570428 g g1 g2 => sp ν n1 w570428 g g1 (g2.trans
        (((LinearMap.finrank_range_le _).trans_eq (finrank_fin_fun ℚ)).trans d1.2.1.1))⟩,
    ⟨y', t', m, ϱ, ψ, a', z', e', dt.mono (h.v858917 R 5)⟩, ⟨⟨1, one_pos, le_rfl, fun i j => by simp⟩,
      (LinearMap.finrank_range_of_inj i).trans (finrank_fin_fun ℚ), l.lie,
      fun y h => (congrArg (· ∈ D'.X) (add_zero _)).mp (l.mem y (w379932.le h)), by simp, f.2.trans (Submodule.span_mono ?_)⟩, w943200.mono (h.v858917 R 4) s2⟩
  rintro _ ⟨ω, c, _, ⟨v, rfl⟩, rfl⟩
  exact ⟨ω, v, c, rfl⟩
end w399838.w424436
