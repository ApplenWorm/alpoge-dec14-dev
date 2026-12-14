import P.M88368
import P.M04252
import P.M49642
import P.M91952
import P.M84747
import P.M10022

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w243304.P
open MvPowerSeries w581521.w397618 w581521.w397618.w534253 w581521.w397618.w534253.w558391 w581521.v169275 w581521.v169275.P w581521.v974137.T
variable {T : w534253} {m : T.w558391} {V : ValuationSubring ℂ} {p : ℕ} {A : Subgroup T.G} {x : T.X} {I : w529675 m} {τ : w213904 T}

theorem v836415 (h : v080436 m A) : m.v080436 A := ⟨h.1, h.2.1, h.2.2⟩
theorem w161593 (h : m.v080436 A) : v080436 m A := ⟨h.op, h.le, h.w225675⟩
theorem w154429 {B : Subgroup T.G} (h : A ≤ B) {f : T.R} (a : f ∈ T.v062926 B) : f ∈ T.v062926 A := fun g k => a g (h k)
theorem w046100 {B : Subgroup T.G} (h : A ≤ B) {f : T.R} (a : f ∈ m.B V B) : f ∈ m.B V A := m.w708764.2 ((m.w708764.1 a).imp_left (w154429 h))
theorem w242344 (l : m.v080436 A) {B : Subgroup T.G} (le : B ≤ m.Γ) {k : Type} [CommRing k] [IsDomain k] (φ ψ : m.B V A →+* k)
    (h : ∀ b : m.B V A, b.1 ∈ T.v062926 B → ψ b = φ b) : ∃ g, ∃ a : g ∈ B, ∀ b, ψ b = φ ⟨_, l.w006465 V (le a) b.2⟩ := by
  letI := l.v453658; letI := l.v089970 V; haveI := m.w836007 l.op; haveI := l.w225675
  obtain ⟨⟨_, g, a, rfl⟩, e⟩ := v974137.T.conj (G := (B.subgroupOf m.Γ).map (QuotientGroup.mk' (A.subgroupOf m.Γ))) (.id _) φ ψ
    (by rintro _ rfl; simp) fun b k => ⟨b, rfl, h b fun g a => congrArg Subtype.val (k ⟨_, ⟨g, le a⟩, a, rfl⟩)⟩
  exact ⟨g, a, e⟩
theorem w966180 : w244553 := fun T m A o => ⟨fun L _ _ a b B le h => by
  obtain ⟨A', i, l⟩ := m.w502688 o
  obtain ⟨g, r, e⟩ := w242344 (V := ⊤) l le (b.comp (Subring.subtype _)) (a.comp (Subring.subtype _)) fun f => h f.1
  exact ⟨g, r, fun f k => e ⟨f, w480886 (w154429 i k)⟩⟩, fun a ⟨c, k, n⟩ => by
  obtain ⟨x, e⟩ := m.w809121 (w409063 (A ⊓ m.Γ)).val (a.comp (Subalgebra.val _)) ((T.up A o).2.1 _ m.op.1) (fun s => s.2)
    (fun s z => (congrArg a z).trans (map_zero a)) (fun i => ⟨_, fun g r => m.w053239 i g r.2⟩) (fun _ => rfl)
    ⟨c, k, (m.w168800 a.toRingHom).1 n⟩
  exact ⟨x, fun f r => e ⟨f, w154429 inf_le_left r⟩⟩⟩
theorem w158240 (h : w082618 m V x I τ) : ∃ c ∈ m.χ, T.ev x (v674267 m c I) ≠ 0 := h.2.1.imp fun _ a => ⟨a.1, fun z => by simpa [z] using a.2⟩
theorem w187593 (G : w161820 m V p) {c} (hc : c ∈ m.χ) (h : T.ev x (v674267 m c I) ≠ 0) (o : A ∈ T.Op) (le : A ≤ m.Γ) {σ : Type}
    (τ τ' : T.R →ₐ[w340002] MvPowerSeries σ ℂ) (a : ∀ f, constantCoeff (τ f) = T.ev x f)
    (a' : ∀ f ∈ T.v062926 A, constantCoeff (τ' f) = T.ev x f) (e : ∀ b, τ' (m.z (I b)) = τ (m.z (I b))) : ∀ f ∈ T.v062926 A, τ' f = τ f := by
  let := Module.compHom ℂ ((T.ev x : T.R →+* ℂ).comp (m.A V ⊤).subtype)
  have b' : ∀ f : m.A V ⊤, constantCoeff (τ' f) = T.ev x f := fun f => a' _ (w154429 le (m.w887954 f.2))
  have k : ∀ μ (f : m.A V ⊤), coeff μ (τ f - τ' f) = 0 := fun μ => by
    induction μ using WellFoundedLT.induction with
    | ind μ ih =>
      have z : ∀ f : m.A V ⊤, constantCoeff (τ f - τ' f) = 0 := fun f => by rw [map_sub, a, b', sub_self]
      obtain rfl | w310890 := eq_or_ne μ 0
      · exact z
      intro f
      obtain ⟨N, q⟩ := (v514491 T m V p G c hc I ℂ).2 (.mk' (fun f => coeff μ (τ f - τ' f)) fun f g => by
        rw [Subring.coe_add, map_add, map_add, add_sub_add_comm, map_add]) (fun f g => by
          have w747348 := w040872 ⊥ (τ f) (τ g - τ' g) w310890 fun _ _ ν l => by rw [ih ν l, mul_zero]; rfl
          have w583709 := w040872 ⊥ (τ' g) (τ f - τ' f) w310890 fun _ _ ν l => by rw [ih ν l, mul_zero]; rfl
          rw [z, zero_mul, sub_zero, AddSubgroup.mem_bot, sub_eq_zero] at w747348 w583709
          change coeff μ (τ (f.1 * g.1) - τ' (f.1 * g.1)) = T.ev x f * coeff μ _ + T.ev x g * coeff μ _
          rw [← a, ← b', ← w747348, ← w583709, ← map_add, map_mul, map_mul]
          exact congrArg _ (by ring)) (by
            rintro ⟨_, r⟩ (⟨b, -, rfl⟩ | ⟨b, rfl⟩)
            exacts [by simp, by simp [e]]) f ⟨_, w705612 G c I⟩ rfl
      exact (mul_eq_zero.1 q).resolve_left (by simpa using fun z => absurd z h)
  haveI := NoZeroDivisors.to_isDomain (MvPowerSeries σ ℂ)
  obtain ⟨g, r, q⟩ := (w966180 T m A o).1 _ (τ').toRingHom (τ).toRingHom _ le_rfl fun f s => Algebra.adjoin_le
    (S := AlgHom.equalizer τ' τ) (Set.range_subset_iff.2 fun i => (sub_eq_zero.1 (MvPowerSeries.ext fun μ => k μ ⟨_, m.w643224 V i⟩)).symm)
    ((m.full f).1 s)
  have i := A.inv_mem_iff.1 (m.w952731 (x := x) o le (inv_mem r) fun f s => by
    rw [← w001073, ← a, ← a' f s]; exact (congrArg constantCoeff (q f s)).symm)
  exact fun f s => (q f s).trans (congrArg τ (s g i))
theorem w487831 : w121271 := fun _ _ _ _ G _ _ _ τ o le h τ' a e => let ⟨_, k, n⟩ := w158240 h; w187593 G k n o le τ τ' h.2.2.1 a e
theorem w163770 {σ : ℂ ≃+* ℂ} {Ψ : T.R ≃+* T.R} (h : ∀ (a : w340002) x, T.ev x (Ψ (algebraMap w340002 _ a)) = σ a) (a : w340002) :
    ∃ b : w340002, b.1 = σ a ∧ Ψ (algebraMap w340002 _ a) = algebraMap w340002 _ b :=
  ⟨⟨σ a, mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 a.2).algHom (σ : ℂ →+* ℂ).toRatAlgHom)⟩, rfl,
    w652441 fun x => by rw [h, AlgHom.commutes]; rfl⟩
theorem w229634 {σ : Type} (a : w340002) : algebraMap w340002 (MvPowerSeries σ ℂ) a = C a.1 := rfl
theorem w731930 (G : w161820 m V p) (c : w082618 m V x I τ) (o : A ∈ T.Op) (le : A ≤ m.Γ) {σ : ℂ ≃+* ℂ} {Ψ : T.R ≃+* T.R}
    (h : ∀ (a : w340002) x, T.ev x (Ψ (algebraMap w340002 _ a)) = σ a) (z : ∀ i, Ψ (m.z i) = m.z i) (v : T.w737117 σ Ψ A x x) :
    ∀ f ∈ T.v062926 A, τ (Ψ f) = map (σ : ℂ →+* ℂ) (τ f) := fun f r => by
  have := w487831 T m V p G A x I τ o le c ⟨(map (σ.symm : ℂ →+* ℂ)).comp ((τ).toRingHom.comp Ψ.toRingHom), fun a => by
      obtain ⟨b, e, e'⟩ := w163770 h a
      change map (σ.symm : ℂ →+* ℂ) (τ (Ψ (algebraMap w340002 _ a))) = _
      rw [e', AlgHom.commutes, w229634, w229634, map_C, e]
      exact congrArg C (σ.symm_apply_apply _)⟩
    (fun f r => show σ.symm (constantCoeff (τ (Ψ f))) = _ by rw [c.2.2.1, v f r, σ.symm_apply_apply]) (fun b => by
      have := v _ (w154429 le (m.w053239 (I b)))
      change map (σ.symm : ℂ →+* ℂ) (τ (Ψ (m.z (I b)))) = _
      rw [z] at this ⊢
      rw [c.2.2.2, map_add, map_C, map_X]
      exact congrArg (C · + _) (σ.symm_apply_eq.2 this)) f r
  rw [← this]
  exact MvPowerSeries.ext fun μ => (σ.apply_symm_apply _).symm
theorem w272340 (G : w161820 m V p) (c : w082618 m V x I τ) (r : m.v542217 w340002 x) (f : T.R) (a) : coeff a (τ f) ∈ w340002 := by
  obtain ⟨A, l, h⟩ := m.w668241 fun _ : Unit => f
  refine w810138.w954241.v144756 (w810138.F.w774639 w810138.F.w094303) (K := w340002.toSubfield)
    ((Algebraic.countable ℚ ℂ).mono fun a => mem_algebraicClosure_iff.1).to_subtype fun σ k => ?_
  exact (congrArg (coeff a) (w731930 G c l.op l.le (σ := σ) (Ψ := .refl _) (fun a x => ((T.ev x).commutes a).trans (k _ a.2).symm)
    (fun _ => rfl) (fun f _ => (k _ (mem_algebraicClosure_iff.2 (w873009 r f))).symm) f (h ()))).symm
theorem w844965 : w885918 := fun _ _ _ _ G _ _ _ c => ⟨w272340 G c, fun _ _ _ o le s => w731930 G c o le s.1⟩
theorem w415757 (f : T.R) : f = ∑ j ∈ Finset.range ((T.w868153 f).natDegree + 1), (T.w868153 f).coeff j :=
  (w858263 f).symm.trans (by simp [Polynomial.eval_eq_sum_range])
theorem w619267 : w147521 := fun _ m _ _ ⟨_, _, _, _, _, h⟩ => ⟨le_antisymm (fun _ a => h.v308409 (m.w708764.1 a).1 (m.w708764.1 a).2) (m.w152723 le_rfl),
  fun _ f => ⟨m.w708764, fun a => ⟨_, _, fun j => ⟨w279595 f j, w064678 a j⟩, w415757 f⟩⟩⟩
theorem w433644 : w551677 := by
  intro T m E f fin h
  haveI := fin.to_subtype
  obtain ⟨A, l, k⟩ := m.w668241 fun o : Option E => o.elim f (·.1)
  haveI : CharZero T.Ω := charZero_of_injective_ringHom w644635
  have a : ∀ b ∈ m.A ⊤ ⊤, T.ι b ∈ w925012 T ⊤ (.range m.z ∪ E) := m.w349825 (S := (w925012 T ⊤ _).toSubring.comap T.ι)
    (fun c _ => Subfield.subset_closure ⟨_, .inl ⟨c, ⟨trivial, trivial⟩, rfl⟩, rfl⟩) fun i => Subfield.subset_closure ⟨_, .inr (.inl ⟨i, rfl⟩), rfl⟩
  have b : ∀ e ∈ E, T.ι e ∈ w925012 T ⊤ (.range m.z ∪ E) := fun e r => Subfield.subset_closure ⟨_, .inr (.inr r), rfl⟩
  generalize w925012 T ⊤ (.range m.z ∪ E) = L at a b ⊢
  have i : ∀ f, IsAlgebraic L (T.ι f) := fun f => IsIntegral.isAlgebraic ((w810138.w250134.w912447 (algebraMap L T.Ω)).2 fun O c =>
    m.w082776 T.ι O (fun y r => c ⟨_, a y r⟩) (m.w159352 f))
  haveI : Algebra.IsAlgebraic L T.Ω := ⟨fun y => by
    obtain ⟨u, v, -, rfl⟩ := IsFractionRing.div_surjective (A := T.R) y
    exact div_eq_mul_inv (T.ι u) _ ▸ (i u).mul (i v).inv⟩
  haveI : IsAlgClosure L (AlgebraicClosure T.Ω) := ⟨inferInstance, Algebra.IsAlgebraic.trans L T.Ω _⟩
  let j := algebraMap T.Ω (AlgebraicClosure T.Ω)
  obtain ⟨y, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) (j (T.ι f))).2 fun s => by
    obtain ⟨g, r, q⟩ := (w966180 T m A l.op).1 _ (s.toRingEquiv.toRingHom.comp (j.comp T.ι)) (j.comp T.ι) _ le_rfl fun y r =>
      s.commutes ⟨_, a y (m.w903388 r)⟩
    exact (q f (k none)).trans (congrArg _ (h g r fun e t => w644635 (j.injective ((q e (k (some ⟨e, t⟩))).symm.trans (s.commutes ⟨_, b e t⟩)))))
  exact (j.injective e : y.1 = _) ▸ y.2

end w581521.w243304.P
