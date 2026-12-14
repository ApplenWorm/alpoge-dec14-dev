import P.M88254
import P.M28266
import P.M32777

set_option autoImplicit false
noncomputable section
namespace w581521.w030224.w125949
open Matrix w581521.w397618 w581521.w397618.w534253 w581521.v169275 w581521.w243304 w581521.w243304.w256058
open w933418 (v921748 w940399 v261831 w015331 w605271)

variable {D : w063846} {p M N : ℕ} {v : v921748 p} {V : ValuationSubring ℂ} {T : w534253} {m : T.w558391} {𝔱 : w508236 D.n}
theorem w105710 {n : ℕ} (hp : p.Prime) (h : N ∈ w015331 n p) : N.Coprime p :=
  ((Nat.Prime.coprime_iff_not_dvd hp).2 fun k => h.2 p hp k (Dvd.intro _ rfl)).symm
theorem w835507 {ι : Type} (b : Module.Basis ι ℂ (w295602 D.n ℂ)) {h} (a : h ∈ v015092 𝔱) (k : ∀ i, ∃ l : ℤ, ad D.L ℂ h *ᵥ b i = (l : ℂ) • b i) :
    w189078 𝔱 h := ⟨Submodule.span_mono (by rintro _ ⟨x, r, rfl⟩; exact ⟨_, Submodule.subset_span ⟨x, r, rfl⟩, rfl⟩) a, fun x l x0 q => by
  classical
  choose χ k using k
  obtain ⟨i, n⟩ := not_forall.1 (mt b.forall_coord_eq_zero_iff.1 x0)
  have := LinearMap.congr_fun (b.ext (f₁ := b.coord i ∘ₗ (ad D.L ℂ h).mulVecLin) (f₂ := (χ i : ℂ) • b.coord i) fun s => by
    by_cases z : s = i <;> simp [k, z]) x
  rw [LinearMap.comp_apply, mulVecLin_apply, q, map_smul] at this
  exact ⟨χ i, mul_right_cancel₀ n this⟩⟩
theorem w541914 {A : Type} [CommRing A] (I : Ideal A) [I.IsPrime] : ∃ (κ : Type) (_ : Field κ) (r : A →+* κ),
    (∀ a, r a = 0 ↔ a ∈ I) ∧ ∀ b, ∃ a a', b = r a / r a' := by
  refine ⟨FractionRing (A ⧸ I), inferInstance, (algebraMap (A ⧸ I) _).comp (Ideal.Quotient.mk I), fun a =>
    (map_eq_zero_iff (algebraMap (A ⧸ I) _) (IsFractionRing.injective (A ⧸ I) _)).trans Ideal.Quotient.eq_zero_iff_mem, fun b => ?_⟩
  obtain ⟨a, a', -, rfl⟩ := IsFractionRing.div_surjective (A ⧸ I) b
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a'
  exact ⟨a, a', rfl⟩
theorem w081567 (G : w161820 m V p) : ∃ (κ : Type) (_ : Field κ) (r : m.A V ⊤ →+* κ), w583508 r :=
  let ⟨_, _, _, _, _, h⟩ := G; haveI := h.w844389; w541914 (m.v657442 V ⊤)
theorem w715470 {h δ} (k : M ∣ N) (t : v261831 v 𝔱 N h δ) : v261831 v 𝔱 M h δ := by
  obtain ⟨c, rfl⟩ := k
  obtain ⟨a, b, ⟨j, A, e⟩, f⟩ := t
  exact ⟨a, b, ⟨j, (c : ℤ) • A, e.trans (Matrix.ext fun i j => by
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, mul_assoc])⟩, f⟩
theorem w373280 (K : w559729) [f : FiniteDimensional ℚ K] : v783488 fun p v => w565168 K v.V p := ⟨K, f, 1, one_pos, fun _ _ _ _ _ _ s => s⟩
theorem w150567 (D : w063846) : w940399 D D 1 1 := by
  have h : D.Hom D 1 := ⟨fun x => by simp, fun y h => by rwa [Matrix.map_one _ (by simp) (by simp), one_mulVec]⟩
  exact ⟨one_pos, h, 1, h, mul_one _, mul_one _, fun i j => by constructor <;> (rw [one_apply]; split_ifs <;> simp)⟩

theorem w426179 (w905775 : w790561) (nb : w375998) (ta : w719686) (div : w642110) (tor : w804198) (gp : v508713) (den : w277387) (w460962 : w828008) (w159904 : w363655)
    (w050328 : w243304.w701186.w193571) : w848704 := by
  intro D 𝔱 ρ C M T o m on M0 w654583 is
  obtain ⟨K, d, x, _, d0, w322294, w575353, h⟩ := w905775 D 𝔱 ρ C M T o m on M0 w654583 is
  have r' : m.v542217 w340002 x := fun i => mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic (⟨_, w575353 i⟩ : K)).algHom K.val)
  obtain ⟨_, -, ta⟩ := ta D 𝔱 ρ C M T o m on M0 w654583 is x w322294
  refine w157990 (gp D 𝔱 ρ C M T o m on M0 w654583 is) fun r _ hr gp => w157990 (w531484 (w531484 (w373280 K)
    (tor D _ 𝔱 (M * d) on.1 (Nat.mul_pos M0 d0))) (w531484 (w251995 D.n hr.pos) (w531484 (w531484 (w531484 (w378871 h)
      (w378871 (nb D 𝔱 ρ M M0 w654583 on.2.1))) (w809396 gp)) (w531484 (w809396 (w460962 D C M T o m M0 w654583 is)) (w809396 (w159904 D C M T o m M0 w654583 is).2))))) ?_
  rintro p v hp ⟨⟨sp, tr⟩, al, ⟨⟨⟨G, cp, pt, n1, h⟩, nb⟩, gp⟩, w374330, -, w059037, -⟩ Δ y w779923 w978985 w189535
  have w : ∀ s i, ∃ l : ℤ, ad D.L ℂ (ρ.e (s, 1)) *ᵥ ρ.e i = (l : ℂ) • ρ.e i := fun s i =>
    ⟨if s = i.1 then 1 - i.2.1 else 0, by rw [ρ.wt]; split_ifs <;> simp⟩
  choose δ' h' using fun j : Fin T.n => tr _ (w835507 ρ.e (ρ.tor (ρ.J (j.cast o.can.2))) (w _))
  choose δ e using fun j => (o.inj.2 (δ' j)).2 ⟨_, (h' j).1.choose_spec⟩
  obtain rfl := funext e
  obtain ⟨κ, _, r₀, R⟩ := w081567 G
  obtain ⟨s, Φ, φ, f, -⟩ := h sp v.lt κ r₀ δ R h'
  have w899098 : ∀ j, w899098 m m (δ j)⁻¹ ≤ p + 1 := fun j => (w822690.v453658 hp (n1 (ρ.J (j.cast o.can.2)))).1 _ (by
    simpa only [Set.mem_preimage, one_mul, mul_one] using (nb _).2 v.lt 1 1 1 _ p.coprime_one_left (w150567 D) (mul_one _)
      (Commute.one_left _) (w715470 (by simp) (h' j)))
  have cr : ∀ j, w230289 m m v.V p (s j) (δ j) (Φ j) := fun j => by
    obtain ⟨t, l, l1, w079641, w166225, -⟩ := ta (δ j) (h' j).2.1
    obtain ⟨i, z⟩ := w096560 m (δ j • x)
    have q := w395293 (m := m) t (δ j • x) i
    have q' := w395293 (m := m) (s j) (δ j • x) i
    rw [w166225] at q
    rw [(f.fix.2 j).1, q] at q'
    have lv : ∀ i, v.V.valuation (l (ρ.J i)) = if i = j.cast o.can.2 then v.V.valuation p else 1 := fun i => by
      have := (h' j).2.2.2 _ (if i = j.cast o.can.2 then 1 else 0) _ (ρ.e.ne_zero (ρ.J i, 0)) (by
        rw [ρ.wt]; simp [eq_comm]) (l1 _)
      split_ifs at this ⊢ <;> simpa using this
    refine ⟨⟨o.can.1, G, G, cp⟩, ⟨(f.pf j).pb, ?_⟩, w899098 j⟩
    rw [← mul_right_cancel₀ z q']
    refine ⟨?_, by simpa [lv] using congrArg v.V.valuation w079641⟩
    rw [eq_div_of_mul_eq z q.symm, ← inv_inv (δ j), ← w001073]
    exact div_mem (r' _) (v343061 r' _)
  obtain ⟨Δ', le, 𝒦, 𝒥, g, l⟩ := gp δ Δ w779923 fun j => ⟨w715470 (dvd_mul_right M d) (h' j),
    div T m m v.V p _ _ _ x (cr j) ⟨pt, (f.fix.2 j).1.symm ▸ pt⟩⟩
  have w807418 := den T m m v.V p κ κ r₀ r₀ G G R R cp x s δ Φ φ Δ' 𝒦 𝒥 f r' (fun η a => by
    obtain ⟨j, k⟩ := ((w779923 η).1 (le a)).1
    refine w374330 (fun _ α c k ⟨_, i⟩ => ?_) _ (w105710 hp (al j)) (.inl (al j)) η k η (Subgroup.mem_zpowers η)
    obtain ⟨x', e⟩ : w933418.v159054 α c ∈ Set.range o.pr := o.im.1.ge (k.2.1.2 c i.1)
    exact e ▸ (w059037 x').2 (w115587 cp x')) g w899098 fun j => ⟨(l j).1, w050328 T m v.V p G _ (l j).1 (l j).2⟩
  obtain ⟨t, rfl⟩ := (o.im.2 x y).1 (w322294.trans w978985.symm)
  refine fun a va => w807418 a fun η k u u1 => ?_
  have := va η (le k) (u * t⁻¹) (by simp [u1, w640040 pt w189535])
  rwa [T.w067924, mul_smul, inv_smul_smul] at this

end w581521.w030224.w125949
