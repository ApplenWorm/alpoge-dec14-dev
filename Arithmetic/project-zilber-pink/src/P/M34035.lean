import P.M81382

set_option autoImplicit false
noncomputable section
namespace w581521.w167885.v458626
open Matrix MvPolynomial NumberField w581521.w933418 w128585 IsLocalRing
open Subring (inclusion)
open w704916 (v463352 w915899)
variable {D : w063846} {C : D.v410370} {s : v088177} {K : w559729} {W : w128585 D C s K} {l N : ℕ} {H : w692049.w555103 s.N l} {p : ℕ} [hp : Fact p.Prime] {v : v921748 p}
  {M M' d : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {δ : W.w704127 v M R} {δ' : W.w704127 v M' R'} {a : w289150 v C s M} {b : w289150 v C s M'}
  {ι : R →+* a.R} {ι' : R' →+* b.R} {y : w295602 D.n ℝ} {α : w427199 D.n ℚ} {j : Fin W.n} {i : Fin (C.r 3)} {E : Matrix (Fin s.N) (Fin D.n) ℂ}
  (A : W.w706838 H N) (P : W.w022746 N v)
include A P

theorem v807956 (w278648 : w877933) (w619158 : w942839) (w551451 : w982116) (w058604 : w516009) (w700363 : w315808) (h : v753664 a δ ι) (r : a.R) (n : ¬ (p : a.R) ∣ r) :
    ∃ a' ∈ W.v117384 v M, ∃ η, w859874 a a' r η := by
  obtain ⟨r₀, e⟩ := h.cp.2.2.1 r
  have w779923 := w336409 w278648 δ.w779923 (a := r₀) fun u => n (by simpa using e.add (w269440 ι u))
  set w009972 := algebraMap R (Localization.Away r₀) with e₀
  obtain ⟨x, y, t, -⟩ := (w551451 _ _ _ _ W _ H _ A p v P M R δ).2.2.2 _ w009972 w779923 1 fun u =>
    ((Ideal.Quotient.isDomain_iff_prime _).1 w779923.2.2).ne_top ((Ideal.eq_top_iff_one _).2 (Ideal.mem_span_singleton.2 u))
  obtain ⟨a', ι', h'⟩ := mk A P w619158 w058604 (push δ w009972 w779923 x t)
  obtain ⟨η, e', -⟩ := lift w619158 h a'.w619158 (ι'.comp w009972)
  have c : ∀ q, η (ι q) = ι' (w009972 q) := RingHom.congr_fun e'
  have d := c r₀ ▸ w102785 η e
  refine ⟨a', v509008 h', η, w118672 A P w700363 h' h (w009972 := w009972) ⟨rfl, rfl, fun _ => rfl⟩ (fun _ _ t => t) e',
    w841412 a'.w619158 ((IsLocalization.Away.algebraMap_isUnit r₀).map ι') d, fun q => ?_, fun q u => ?_, fun x y E u => ?_, fun T _ f k u => ?_⟩
  · obtain ⟨q₁, e₁⟩ := h'.cp.2.2.1 q
    obtain ⟨k, q₀, e₂⟩ := IsLocalization.Away.surj r₀ q₁
    refine ⟨ι q₀, k, ?_⟩
    convert ((d.trans (sub_dvd_pow_sub_pow _ _ k)).mul_right q).add (e₁.mul_left (ι' (w009972 r₀) ^ k)) using 1
    rw [c, e₀, ← e₂, map_mul, map_pow]; ring
  · obtain ⟨q₀, e₁⟩ := h.cp.2.2.1 q
    simpa using e₁.add (w269440 ι (((w278648 _ R _ δ.w779923.1).2.2.2.1 _ w009972).2 p (w372486 r₀) δ.w779923 w779923 q₀ (h'.cp.2.2.2 _
      (by simpa [c] using u.sub (w102785 η e₁)))))
  · have := (h.on _ _ _).1 u
    rw [RingHom.comp_assoc, e'] at this
    exact (h'.on _ _ _).2 this
  · have u₀ : IsUnit ((f.comp ι) r₀) := w841412 k u (dvd_sub_comm.1 (w102785 f e))
    obtain ⟨f', e₁, w367532⟩ := lift w619158 h' k (IsLocalization.Away.lift r₀ u₀)
    refine ⟨f', w145165 w619158 h k ?_, fun g u => w367532 g (IsLocalization.ringHom_ext (Submonoid.powers r₀) ?_)⟩
    · rw [RingHom.comp_assoc, e', ← RingHom.comp_assoc, e₁, IsLocalization.Away.lift_comp]
    · rw [IsLocalization.Away.lift_comp, RingHom.comp_assoc, ← e', ← RingHom.comp_assoc, u]
theorem w600836 (w619158 : w942839) (w409117 : w008826) (new : w146940) (w058604 : w516009) {φ : W.S j →+* R} {g} (w368920 : φ.Etale) (is : v463352 (W.P j) W.𝒬 φ g) {x : R →+* v.V}
    (t : W.w300491 y (w427383 v (x.comp φ))) : ∃ a ∈ W.v117384 v 3, ∃ (ψ : R →+* a.R) (x' : a.R →+* v.V), x'.comp ψ = x ∧ (∀ r, ∃ r₀, (p : a.R) ∣ r - ψ r₀) ∧
      (∀ ξ y E, a.w662836 ξ y E ↔ W.w300491 y ((w427383 v (ξ.comp ψ)).comp φ) ∧ E = g.map (w427383 v (ξ.comp ψ)) * W.E j y) ∧
      ∀ b, a.t b = ψ (φ ((W.P j).t b)) ∧ w915899 (W.P j) (ψ.comp φ) (g.map ψ) (a.d b) (a.A b) := by
  obtain ⟨Q, _, δ, η, x', rfl, w459056, eg, c, rfl, t', k⟩ := (new _ _ _ _ W _ H _ A p v P).2.1 3 j _ (w409117 _ _ _ _ W _ H _ A p v P j).1 _ y R φ g x
    (w073250 P (Nat.coprime_one_left p)).2 t w368920 is rfl
  have c' : ∀ r : δ.S, δ.lam r = η (φ ⟨r, w459056.le r.2⟩) := fun r => (c ⟨r, _⟩).symm
  obtain ⟨a, ι, h⟩ := mk A P w619158 w058604 δ
  obtain ⟨z, rfl, -⟩ := on w619158 P h t'
  refine ⟨a, v509008 h, ι.comp η, z, rfl, fun r => ?_, fun ξ y E => (h.on ξ y E).trans (and_congr ⟨fun t r => ?_, fun t r => ?_⟩ (by rw [eg]; rfl)),
    fun b => ?_⟩
  · obtain ⟨q, e⟩ := h.cp.2.2.1 r
    obtain ⟨_, m, e'⟩ := k q
    obtain ⟨r₀, rfl⟩ := (sup_le le_rfl fun _ ⟨r, e⟩ => ⟨_, (c' r).symm.trans e⟩ : η.range ⊔ δ.lam.range ≤ η.range) m
    exact ⟨r₀, by simpa using e.add (w102785 ι e')⟩
  · exact (congrArg (fun z => W.w820043 y r (ξ (ι z) : ℂ)) (c r)).mpr (t ⟨r.1, _⟩)
  · exact (congrArg (fun z => W.w820043 y r (ξ (ι z) : ℂ)) (c' r)).mpr (t ⟨r.1, _⟩)
  · have := h.t b
    rwa [← show η.comp φ = δ.φ from RingHom.ext c, eg] at this
theorem v066965 (sat : w404137) (h : v753664 a δ ι) {f} (co : v209447 a i f) : ∃ h : (a.R ⧸ Ideal.span {(p : a.R)})ˣ,
    h.1 ∈ Subring.closure (Set.range fun j => Ideal.Quotient.mk _ (f j)) ∧
      (Subring.closure (insert h⁻¹.1 (Set.range fun j => Ideal.Quotient.mk _ (f j)))).subtype.Etale := by
  obtain ⟨s1, -, w624511, -⟩ := sat _ _ _ _ W _ H _ A p v P M R δ a ι h
  obtain ⟨F, w368920, w772004⟩ := a.w368920
  set π := Ideal.Quotient.mk (Ideal.span {(p : a.R)})
  let ψ := π.comp (ι.comp δ.φ)
  let f₀ : _ → W.S δ.j := fun l => ⟨_, A.w618466 l⟩
  let κ := W.κ.codRestrict (W.S δ.j) A.w011437
  have r : ∀ l, π (f l) * ψ (f₀ i) = ψ (f₀ l) := fun l => (map_mul π _ _).symm.trans (congrArg π ((w624511 f₀ fun _ => rfl).2 i f co l))
  have w247127 := (r (W.i δ.j)).trans ((congrArg ψ (Subtype.ext (div_self (A.w096560 _)))).trans (map_one ψ))
  have m : ∀ l, π (f l) ∈ Subring.closure (Set.range fun j => π (f j)) := fun l => Subring.subset_closure ⟨l, rfl⟩
  have w383109 := m (W.i δ.j)
  generalize π (f (W.i δ.j)) = w at w247127 w383109
  have fl : ∀ l, π (f l) = w * ψ (f₀ l) := fun l => by rw [← r l]; linear_combination (-π (f l)) * w247127
  have w776711 : ∀ b (T : Subring _), ψ (κ b) ∈ T := fun b T => by
    obtain ⟨z, u⟩ := w776711 A P b
    have : (p : a.R) ∣ ι (δ.φ (κ b)) - z := by_contra fun n => by
      obtain ⟨x, y, E, t, k⟩ := s1 _ n
      rw [map_sub, map_intCast] at k
      exact w786214 v (isUnit_of_dvd_unit (u y _ ((w373776 h t).v163401 δ.w797567.le (κ b))) k)
    exact ((Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 this)).trans (map_intCast π z)).symm ▸ intCast_mem T z
  obtain ⟨e, sc⟩ := A.w443571 δ.j
  let h₀ : W.S δ.j := ⟨_, A.w612190 δ.j⟩
  have mU : w ^ e * ψ h₀ ∈ Subring.closure (Set.range fun j => π (f j)) := by
    rw [show h₀ = eval₂ κ f₀ (W.U δ.j) from Subtype.ext (eval₂_comp_left (W.S δ.j).subtype κ f₀ _).symm, eval₂_comp_left, ← sc]
    exact eval₂_mem (fun _ _ => w776711 _ _) fun l => (fl l ▸ m l :)
  obtain ⟨-, n', h'⟩ := (A.w842204 (j := δ.j)).1 le_rfl
  have n1 : (N : a.R ⧸ _) * ψ ⟨_, n'⟩ = 1 := by
    rw [← map_natCast ψ, ← map_mul, ← map_one ψ]; exact congrArg ψ (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 A.fin.2.2.1.ne')))
  have h1 : ψ h₀ * ψ ⟨_, h'⟩ = 1 := by rw [← map_mul, ← map_one ψ]; exact congrArg ψ (Subtype.ext (mul_inv_cancel₀ (A.gen _).2.1))
  have e1 : N * w * (w ^ e * ψ h₀) * ψ (⟨_, n'⟩ * f₀ i ^ (e + 1) * ⟨_, h'⟩) = 1 := by
    have := congrArg (· ^ (e + 1)) w247127
    simp only [map_mul, map_pow, one_pow] at this ⊢
    exact Eq.trans (by ring) ((congrArg₂ (· * ·) (congrArg₂ (· * ·) n1 h1) this).trans (by simp))
  refine ⟨Units.mkOfMulEqOne _ _ e1, mul_mem (mul_mem (natCast_mem _ _) w383109) mU, ?_⟩
  have le := Subring.closure_mono (Set.subset_insert (Units.mkOfMulEqOne _ _ e1)⁻¹.1 (Set.range fun j => π (f j)))
  have w136914 : ∀ c c' b, c * c' = N * w * (w ^ e * ψ h₀) → c' ∈ Subring.closure (Set.range fun j => π (f j)) → c * b = 1 →
      b ∈ Subring.closure (insert (Units.mkOfMulEqOne _ _ e1)⁻¹.1 (Set.range fun j => π (f j))) := fun c c' b u k o => by
    convert mul_mem (le k) (Subring.subset_closure (Set.mem_insert _ _)) using 1
    rw [← u, mul_assoc] at e1
    exact left_inv_eq_right_inv ((mul_comm _ _).trans o) e1
  refine w533269 (i := map (Int.castRingHom (ZMod p))) (ψ := ψ) (map_surjective _ ZMod.intCast_surjective) (ringHom_ext' (RingHom.ext_int _ _) fun b => ?_)
    (A.w368920 δ.j).1 w368920 w247127 (le w383109) (fun q => Subring.mem_comap.1 (w831808 A _ (fun b => Subring.mem_comap.2 (w776711 b _)) (fun l => ?_) (fun c _ b o u => ?_) q)) fun T u u' => Subring.closure_le.2
      (Set.insert_subset (u' _) (Set.range_subset_iff.2 fun l => (fl l).symm ▸ mul_mem u (u' _)))
  · simp only [RingHom.comp_apply, map_X, w772004, eval₂Hom_X', (h.t b).1, ψ]
  · exact Subring.mem_comap.2 (r l ▸ mul_mem (le (m l)) (w136914 w (N * _) _ (by ring) (mul_mem (natCast_mem _ _) mU) w247127) :)
  · have o := (map_mul ψ _ _).symm.trans ((congrArg ψ o).trans (map_one ψ))
    rcases u with rfl | rfl
    · exact w136914 _ (w * _) _ (by rw [map_natCast]; ring) (mul_mem w383109 mU) o
    · exact w136914 (ψ h₀) (N * w ^ (e + 1)) _ (by ring) (mul_mem (natCast_mem _ _) (pow_mem w383109 _)) o
omit A P

theorem v799816 (conn : w704916.w911734) (w107538 : w951829) (w278648 : w877933) (w619158 : w942839) (w841737 : w594407) (w409117 : w008826) (w551451 : w982116) (new : w146940) (w058604 : w516009) (w700363 : w315808)
    (sat : w404137) : w171972 := by
  intro D C s K W l H N A p hp v P 𝒢 ok
  refine ⟨?_, fun g m x y E t => ?_, fun e i y e0 c k => ?_, ?_⟩
  · rintro M a ⟨R, _, δ, ι, h⟩
    exact v807956 A P w278648 w619158 w551451 w058604 w700363 h
  · obtain ⟨j, φ, g₀, h⟩ := ok.2.1 g m
    obtain ⟨a, u, ψ, x', e, k, o, c⟩ := w600836 A P w619158 w409117 new w058604 h.w368920.1 h.w368920.2 (x := x) ((h.on _ _ _).1 t).1
    have w368920 : ∀ b, ψ (g.t b) = a.t b := fun b => by rw [(c b).1, (h.t b).1]
    refine ⟨a, u, ψ, x', e, fun b => ⟨w368920 b, congrFun (((conn s _ _ (W.P j) (ψ.comp φ) (A.w368920 j).2.1 (w805030 (A.w368920 j).2.2.1 (ψ.comp φ)) _
      (w704916.w380565 h.w368920.2.1 ψ)).1 _ (c b).2.1).unique (w639645 (h.t b).2 ψ fun r => ?_) (c b).2)⟩, k, fun ξ y E => (o ξ y E).trans (h.on _ _ _).symm⟩
    have z : w957932 g.t := (funext fun b => (h.t b).1 : g.t = φ ∘ _) ▸ ((w278648 _ _ _ (A.w368920 j).1).2.2.2.1 _ φ).1.2 h.w368920.1
    have := ((w107538 _ _ _ z).2 g.d g.dt).2 _ ψ ((a.d b).toLinearMap.toAddMonoidHom.comp ψ.toAddMonoidHom) (fun r r' => by
      simp [mul_comm]) r
    simpa [w368920, a.dt] using this
  · haveI := w836694 v.V
    haveI := (CharP.charP_iff_prime_eq_zero hp.out).2 (w231730 v)
    obtain ⟨j, ε, t⟩ := (new _ _ _ _ W _ H _ A p v P).1 y ⟨i, c⟩
    have q : ∀ l, residue _ (⟨_, c.2.2.1 l⟩ : v.V) ^ p ^ e = residue _ ⟨_, c.2.2.1 l⟩ := fun l => by
      rw [← map_pow, ← sub_eq_zero, ← map_sub]; exact w620971.2 (k l)
    have n := A.w889826 t.v509008 t.le
    have r : ∀ l, residue _ (ε ⟨_, A.w618466 l⟩) * residue _ (⟨_, c.2.2.1 (W.i j)⟩ : v.V) = residue _ (⟨_, c.2.2.1 l⟩ : v.V) := fun l =>
      (map_mul _ _ _).symm.trans (congrArg _ (Subtype.ext ((congrArg (· * _) (w725699 A t (c := ⟨_, A.w618466 l⟩) rfl)).trans (div_mul_div_cancel₀ n))))
    obtain ⟨R, _, φ, g, z, w368920, is, w337609, w001209⟩ := A.w657628 j p e hp.out e0 _ ((residue _).comp ε) (w831808 A (RingHom.eqLocus ((iterateFrobenius _ p e).comp
      ((residue _).comp ε)) ((residue _).comp ε)) (fun b => by
        obtain ⟨z, u⟩ := w776711 A P b
        have := (w291323 (u y _ (t ⟨_, A.w011437 b⟩))).trans (map_intCast _ z)
        exact (congrArg (iterateFrobenius _ p e) this).trans ((map_intCast _ z).trans this.symm)) (fun l => by
        have := q l
        rw [← r l, mul_pow, q] at this
        exact mul_right_cancel₀ (right_ne_zero_of_mul (r i ▸ w422235.2 (by simp [c.2.1]))) this) fun a u b o _ =>
      left_inv_eq_right_inv (a := residue _ (ε a)) ((congrArg (_ * ·) u.symm).trans (by rw [← map_mul, mul_comm, o, map_one]))
        (by rw [RingHom.comp_apply, ← map_mul, ← map_mul, o, map_one, map_one]))
    obtain ⟨x, ⟨rfl, rfl⟩, -⟩ := (w841737 _ _ φ w368920).1 v.V ε z w337609
    obtain ⟨a, u, ψ, x', rfl, w, o, -⟩ := w600836 A P w619158 w409117 new w058604 w368920 is t
    refine ⟨a, u, x', _, (o _ _ _).2 ⟨t, rfl⟩, fun f => (w620971 (a := x' f ^ p ^ e - x' f)).1 ?_⟩
    obtain ⟨r₀, w⟩ := w f
    rw [map_sub, map_pow, w291323 (w102785 x' w)]
    exact sub_eq_zero.2 (w001209 r₀)
  · rintro M a ⟨R, _, δ, ι, h⟩ i f
    exact v066965 A P sat h

end w581521.w167885.v458626
