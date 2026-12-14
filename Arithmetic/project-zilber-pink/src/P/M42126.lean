import P.M52569
import P.M81335

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w243304.Q
open Matrix w581521.L w581521.w397618 w581521.w397618.w534253 w581521.w397618.w534253.w558391 w581521.v169275
open w581521.w243304.P hiding v836415
open w581521.w234091.v747052 (w418333 w096662)
open w581521.w234091 (w892880 w277309 w895498 w608540 w125699 w917721 w587449 w825642 w964141 v674970 w912113)
open w581521.w933418 (v921748 w940399 Eqv w932892 v261831 w524132 v083616 v159054 v836415 w015331 w605271 w467740)
variable {D : w063846} {p d M N j e : ℕ} {v : v921748 p} {V : ValuationSubring ℂ} {C : D.v410370} {T : w534253} {o : w057085 T D} {m : T.w558391} {g g' : T.G}
  {γ γ' : w473129 D.n} {A : Subgroup T.G} {x x' : T.X} {σ : ℂ ≃+* ℂ} {u : ℕ → w427199 D.n ℤ} {E : w427199 D.n ℂ} {c y y' : w295602 D.n ℝ} {𝔱 : w508236 D.n}

theorem w267705 (h : o.mat g = w277309 γ.1) (k : o.mat g' = w277309 γ'.1) : o.mat (g * g') = w277309 (γ * γ').1 := by rw [map_mul, h, k, ← w418333]; rfl
theorem w686974 (h : o.mat g = w277309 γ.1) : o.mat g⁻¹ = w277309 γ⁻¹.1 :=
  left_inv_eq_right_inv (a := w277309 γ.1) (by rw [← h, ← map_mul, inv_mul_cancel, map_one]) (w619373 (R := ℚ) γ).1
theorem w767537 (h : o.mat g = w277309 γ.1) (n : ℕ) : o.mat (g ^ n) = w277309 (γ ^ n).1 := by
  induction n with
  | zero => rw [pow_zero, pow_zero, map_one]; exact w086039.symm
  | succ n i => rw [pow_succ, pow_succ]; exact w267705 i h
theorem w019438 (h : o.mat g = w277309 γ.1) (x : T.X) : o.pr (g • x) = v089970 γ (o.pr x) := by rw [o.eqv, h, w149260]
theorem w782745 (t : ℂˣ) (x : T.X) : o.pr (t • x) = o.pr x := ((o.im.2 _ _).2 ⟨t, rfl⟩).symm
theorem w309754 (x : T.X) : o.pr x ∈ D.X := o.im.1.le ⟨x, rfl⟩
theorem w160604 (is : Is o 1 C M m) : g ∈ m.Γ ↔ ∃ γ ∈ D.w499190 M, o.mat g = w277309 γ.1 := by simpa using is.w499190 g
theorem w072620 (is : Is o 1 C M m) (h : γ ∈ D.w499190 M) : ∃ g ∈ m.Γ, o.mat g = w277309 γ.1 :=
  let ⟨g, e⟩ := (o.inj.2 _).2 (w508714 h); ⟨g, (w160604 is).2 ⟨γ, h, e⟩, e⟩
theorem w150567 (D : w063846) : w940399 D D 1 1 := by
  have h : D.Hom D 1 := ⟨by simp, fun y hy => by simpa using hy⟩
  exact ⟨one_pos, h, 1, h, one_mul _, one_mul _, fun i j => by simp only [one_apply]; split_ifs <;> simp⟩
theorem w719260 (w845117 : w930257) (C : D.v410370) : ∃ (T : w534253) (o : w057085 T D) (m : T.w558391), Is o 1 C 3 m :=
  let ⟨T, o, h⟩ := w845117 D 1 (fun _ => D) (fun _ => C) (fun _ => 1) (fun _ => 3) one_pos fun _ => ⟨⟨1, w150567 D⟩, three_pos, dvd_rfl⟩
  ⟨T, o, h 0⟩
theorem w091934 {t : ℂˣ} (h : ∀ i, T.ev (t • x) (m.z i) = T.ev x (m.z i)) : t = 1 := by
  obtain ⟨c, k, n⟩ := ((m.w715738 _).1 ⟨x, rfl⟩).1
  obtain ⟨i, r⟩ := Finsupp.support_nonempty_iff.2 (show c ≠ 0 by rintro rfl; exact m.w872670.1.ne (by simpa using m.w872670.2 _ k))
  exact Units.ext ((mul_eq_right₀ (n i r)).1 (by simpa using (m.w617143 i t x).symm.trans (h i)))
theorem w105710 {n : ℕ} (hp : p.Prime) (h : N ∈ w015331 n p) : N.Coprime p :=
  ((Nat.Prime.coprime_iff_not_dvd hp).2 fun k => h.2 p hp k (Dvd.intro _ rfl)).symm
theorem w977447 (hp : p.Prime) (h : N.Coprime p) : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; exact hp.one_lt.ne' (by simpa using h))
theorem w793777 (inj : w256031) (G : w161820 m V p) {I τ} (c : w082618 m V x I τ) (r : m.v542217 w340002 x) : w931005 m V (p ^ 0) 1 1 AlgEquiv.refl x I τ :=
  ⟨⟨c, r⟩, ⟨fun _ _ => by simp, by simp⟩, fun i => ⟨w263753 inj G c (m.w643224 V i), fun j a => by simp [mul_comm]⟩⟩
def w256086 (C : D.v410370) (o : w057085 T D) (m : T.w558391) (x : T.X) (σ : ℂ ≃+* ℂ) : Prop := (∀ i, σ (T.ev x (m.z i)) = T.ev x (m.z i)) ∧
  ∀ y y' u, C.w180751 σ y y' u → ∃ Ψ, w696799 C o m 3 σ u Ψ
theorem w280832 (is : Is o 1 C 3 m) (r : m.v542217 w340002 x) : ∃ K : w559729, FiniteDimensional ℚ K ∧ m.v542217 K x ∧ ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) →
    ∀ x', m.v542217 K x' → w256086 C o m x' σ := by
  obtain ⟨ζ, a, h⟩ := is.w083164
  refine ⟨.adjoin ℚ (Set.range fun i : Option m.κ => i.elim ζ fun i => T.ev x (m.z i)), IntermediateField.finiteDimensional_adjoin
    (Set.forall_mem_range.2 (Option.forall.2 ⟨a.isIntegral, fun i => (mem_algebraicClosure_iff.1 (r i)).isIntegral⟩)),
    fun i => IntermediateField.subset_adjoin _ _ ⟨some i, rfl⟩, fun σ f x' k => ⟨fun i => f _ (k i), fun y y' u n => ?_⟩⟩
  simpa only [w696799, w221738, Matrix.one_mul, Matrix.mul_one] using
    h σ y y' u (f _ (IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩)) n (C.wf _ _ _ _ n).2.2.1
def w704268 (C : D.v410370) (o : w057085 T D) (m : T.w558391) (v : v921748 p) : Prop := ∀ σ y y' u Ψ (N : ℕ) j A, C.w180751 σ y y' u → w217210 3 (u 3) 1 →
  w696799 C o m 3 σ u Ψ → N.Coprime p → w794411 v o (3 * N) j A → (∀ f, Ψ f ∈ T.v062926 A ↔ f ∈ T.v062926 A) ∧ ∀ d ∈ m.Γ, ∀ d' ∈ m.Γ,
    (∀ f ∈ T.v062926 A, Ψ (T.ρ d f) = T.ρ d' (Ψ f)) → w822690 v N j (w277309 (u (N * p ^ j)) * o.mat d) (o.mat d' * w277309 (u (N * p ^ j)))
section
variable (P : w071842 D E) (i : w996845 v E)
include P i
theorem w941702 (l : w794411 v o N j A) (g : T.G) : ∀ γ ∈ D.w499190 (N * p ^ j), o.mat g = w277309 γ.1 → g ∈ A := fun γ h e =>
  (l g).2 ⟨γ, ⟨w912113 (Dvd.intro _ rfl) h, w086039 (n := D.n) ▸ (w478941 P i (w751940 h)).2⟩, e⟩
theorem w445694 (hp : p.Prime) (w314287 : 0 < N) (k : w234091.w966720 u) {α} :
    w822690 v N j α (w277309 (u (N * p ^ j))) ↔ Eqv p N α (w277309 (u N)) ∧ w932892 v D j α (w277309 (u (p ^ j))) := by
  have z := Nat.mul_pos w314287 (pow_pos hp.pos j)
  have a := w418969 (l := p) (k N _ z (Dvd.intro _ rfl))
  have b := (w486065 (v := v) (k (p ^ j) _ z (Dvd.intro_left _ rfl))).r i.1
  rw [w822690, w741378 P i, w741378 P i]
  exact and_congr ⟨fun h => w104452 h (w136838 a), fun h => w104452 h a⟩
    ⟨fun h => (h.add b.v480196).v376620 (by noncomm_ring), fun h => (h.add b).v376620 (by noncomm_ring)⟩
theorem w501846 (hp : p.Prime) (mk : w704268 C o m v) (f : w256086 C o m x σ) (n : C.w180751 σ (o.pr x) (o.pr x) u) (k : N.Coprime p)
    (l : w794411 v o (3 * N) j A) (le : A ≤ m.Γ) {Ψ} (a : w696799 C o m 3 σ u Ψ) : w715144 m σ Ψ A x := by
  obtain ⟨s, h⟩ := a.2.2 _ A (Nat.mul_pos (Nat.mul_pos three_pos (w977447 hp k)) (pow_pos hp.pos j)) (w941702 P i l) x x u n w608540
  obtain rfl := w091934 (t := s) fun i => by rw [← f.1, ← h _ (w154429 le (m.w053239 i)), a.2.1]
  exact ⟨a.1, a.2.1, (mk σ _ _ u Ψ N j A n (C.wf _ _ _ _ n).2.2.1 a k l).1, by rwa [one_smul] at h⟩
theorem w237743 (w422961 : w065527) (is : Is o 1 C 3 m) (G : w161820 m v.V p) (cp : m.w388782 v.V) (mk : w704268 C o m v) {s Φ I τ}
    (B : w931005 m v.V (p ^ e) s g Φ x I τ) (F : w335949 v.V (p ^ e) σ) (f : w256086 C o m x σ) (n : C.w180751 σ (o.pr x) (o.pr x) u) (k : N.Coprime p)
    (l : w794411 v o (3 * N) j A) (L : v080436 m A) (w368920 : m.w862183 v.V A) : w773707 v 3 (w899098 m m g).factorial N j (o.mat g) u := fun γ h => by
  obtain ⟨Ψ, a⟩ := f.2 _ _ u n
  obtain ⟨g₀, r, q⟩ := w072620 is h
  obtain ⟨d, d1, d2, d3⟩ := w422961 T m v.V p G e s g Φ x I τ σ Ψ A B F (w501846 P i G.1 mk f n k l L.2.1 a) L w368920 cp g₀ r
  obtain ⟨b, -, w747348⟩ := (w160604 is).1 d1.1
  obtain ⟨b', -, w583709⟩ := (w160604 is (g := g * d * g⁻¹)).1 d1.2
  obtain ⟨w, w247127, w187560⟩ := (l _).1 d2
  obtain rfl : b⁻¹ * γ ^ _ = w := Units.ext (w096662 ((w267705 (w686974 w747348) (w767537 q _)).symm.trans w187560))
  have := (mk σ _ _ u Ψ N j A n (C.wf _ _ _ _ n).2.2.1 a k l).2 d d1.1 _ d1.2 d3
  refine ⟨b, b', ⟨w912113 (Dvd.intro_left _ rfl) w247127.1, w247127.2⟩, show w277309 b'.1 * _ = _ * w277309 b.1 from ?_, ?_⟩
  · rw [← w747348, ← w583709, ← map_mul, ← map_mul, inv_mul_cancel_right]
  · rwa [w747348, show o.mat ((MulAut.conj g).toMonoidHom d) = _ from w583709] at this
end
theorem w835507 {ι : Type} (b : Module.Basis ι ℂ (w295602 D.n ℂ)) {h} (a : h ∈ v015092 𝔱) (k : ∀ i, ∃ l : ℤ, ad D.L ℂ h *ᵥ b i = (l : ℂ) • b i) :
    w189078 𝔱 h := ⟨Submodule.span_mono (by rintro _ ⟨x, r, rfl⟩; exact ⟨_, Submodule.subset_span ⟨x, r, rfl⟩, rfl⟩) a, fun x l x0 q => by
  classical
  choose χ k using k
  obtain ⟨i, n⟩ := not_forall.1 (mt b.forall_coord_eq_zero_iff.1 x0)
  have := LinearMap.congr_fun (b.ext (f₁ := b.coord i ∘ₗ (ad D.L ℂ h).mulVecLin) (f₂ := (χ i : ℂ) • b.coord i) fun s => by
    by_cases z : s = i <;> simp [k, z]) x
  rw [LinearMap.comp_apply, mulVecLin_apply, q, map_smul] at this
  exact ⟨χ i, mul_right_cancel₀ n this⟩⟩
theorem w081567 (G : w161820 m V p) : ∃ (κ : Type) (_ : Field κ) (r : m.A V ⊤ →+* κ), w583508 r := by
  obtain ⟨-, _, _, _, -, h⟩ := G
  haveI := h.w844389
  refine ⟨FractionRing (m.A V ⊤ ⧸ m.v657442 V ⊤), inferInstance, (algebraMap (m.A V ⊤ ⧸ m.v657442 V ⊤) _).comp (Ideal.Quotient.mk _), fun a =>
    (map_eq_zero_iff _ (IsFractionRing.injective (m.A V ⊤ ⧸ m.v657442 V ⊤) _)).trans Ideal.Quotient.eq_zero_iff_mem, fun b => ?_⟩
  obtain ⟨a, a', -, rfl⟩ := IsFractionRing.div_surjective (A := m.A V ⊤ ⧸ m.v657442 V ⊤) b
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a'
  exact ⟨a, a', rfl⟩
theorem w715470 {h δ} (k : M ∣ N) (t : v261831 v 𝔱 N h δ) : v261831 v 𝔱 M h δ := ⟨t.1, t.2.1, w196704 k t.2.2.1, t.2.2.2⟩
theorem w112969 : w119390 fun p _ => p ≠ 3 := w423463 (w330143 three_pos) fun p _ _ h => by rintro rfl; simp at h
theorem w494009 (inj : w256031) (w905775 : w790561) (w664603 : w517581) (w425014 : w379299) (tor : w804198) (t1 : w873909) (w553964 : w256755) (one : One D 𝔱) (ρ : w816339 D 𝔱)
    (is : Is o 1 C 3 m) : ∃ x, o.pr x = D.y₀ ∧ m.v542217 w340002 x ∧ (w119390 fun p v => w161820 m v.V p ∧ m.w388782 v.V ∧ m.w300491 v.V x) ∧ v783488 fun p v =>
      ∃ δ, w568236 v D.y₀ 𝔱 (o.mat δ) ∧ (∀ (t : ℂˣ) I τ, w082618 m v.V (t • x) I τ → m.v542217 w340002 (t • x) → ∃ s Φ, w931005 m v.V p s δ Φ (t • x) I τ) ∧
        ∀ (N : ℕ) j A, N.Coprime p → w794411 v o (3 * N) j A → v080436 m A → m.w862183 v.V A := by
  obtain ⟨K, d, x, _, d0, w322294, r, h⟩ := w905775 D 𝔱 ρ C 3 T o m one three_pos dvd_rfl is
  have r' : m.v542217 w340002 x := fun i => mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic (⟨_, r i⟩ : K)).algHom K.val)
  refine ⟨x, w322294, r', w423463 (w736680 h) fun _ _ _ a => ⟨a.1, a.2.1, a.2.2.1⟩, w157990 (w531484 (w531484 (w373280 K)
    (tor D _ 𝔱 (3 * d) one.1 (by positivity))) (w575378 (w675419 (w675419 (w736680 h) w112969)
      ((w553964 D C 3 T o m three_pos dvd_rfl is).2.2 _ 𝔱 one.1)))) ?_⟩
  rintro p v hp ⟨⟨sp, tr⟩, ⟨⟨G, -, pt, -, h⟩, w042049⟩, w553964⟩
  have w : ∀ s i, ∃ l : ℤ, ad D.L ℂ (ρ.e (s, 1)) *ᵥ ρ.e i = (l : ℂ) • ρ.e i := fun s i =>
    ⟨if s = i.1 then 1 - i.2.1 else 0, by rw [ρ.wt]; split_ifs <;> simp⟩
  choose δ' h' using fun j : Fin T.n => tr _ (w835507 ρ.e (ρ.tor (ρ.J (j.cast o.can.2))) (w _))
  choose δ e using fun j => (o.inj.2 (δ' j)).2 ⟨_, (h' j).1.choose_spec⟩
  obtain rfl := funext e
  obtain ⟨κ, _, r, R⟩ := w081567 G
  obtain ⟨s, Φ, φ, f1, f2⟩ := h sp v.lt κ r δ R h'
  have b := w664603 T m m v.V p κ κ r r G G R R x s δ Φ φ f1 f2
  have k : ∀ L : List (Fin T.n), let a := (L.map fun j => ρ.e (ρ.J (j.cast o.can.2), 1)).sum
      (a ∈ v015092 𝔱 ∧ ∀ i, ∃ l : ℤ, ad D.L ℂ a *ᵥ ρ.e i = (l : ℂ) • ρ.e i) ∧ v261831 v 𝔱 3 a (o.mat (L.map δ).prod) := fun L => by
    induction L with
    | nil => exact ⟨⟨zero_mem _, fun i => ⟨0, by simp [w611040]⟩⟩, by
        rw [List.map_nil, List.map_nil, List.prod_nil, map_one, List.sum_nil]
        refine ⟨⟨0, by simpa using w150567 D⟩, fun a _ => one_mulVec a, w759140, fun y k l w253539 a b => ?_⟩
        rw [w611040, zero_mulVec, eq_comm, smul_eq_zero_iff_left w253539, Int.cast_eq_zero] at a
        rw [w501138, one_mulVec] at b
        rw [a, ← smul_left_injective ℂ w253539 ((one_smul ℂ y).trans b), map_one, zpow_zero]⟩
    | cons j L k =>
      simp only [List.map_cons, List.sum_cons, List.prod_cons, map_mul]
      exact ⟨⟨add_mem (ρ.tor _) k.1.1, fun i => let ⟨l, a⟩ := w (ρ.J (j.cast o.can.2)) i; let ⟨l', b⟩ := k.1.2 i
        ⟨l + l', by rw [w512220, add_mulVec, a, b, Int.cast_add, add_smul]⟩⟩, ((t1 D _ 𝔱 one.1).2 p v 3 _ _ _ _ hp w042049
          (w835507 ρ.e (ρ.tor _) (w _)) (w835507 ρ.e k.1.1 k.1.2) (w715470 (Dvd.intro _ rfl) (h' j)) k.2).1⟩
  have ty : w568236 v D.y₀ 𝔱 (o.mat (List.ofFn δ).prod) := by
    have := (k (List.finRange _)).2
    rwa [← Fin.sum_univ_def, ← List.ofFn_eq_map, show ∑ i : Fin T.n, ρ.e (ρ.J (i.cast o.can.2), 1) = Complex.I • v337716 D.y₀ from
      ((finCongr o.can.2).sum_comp fun j => ρ.e (ρ.J j, 1)).trans ρ.w088828.symm] at this
  refine ⟨_, ty, b, fun N j A c l L => ?_⟩
  obtain ⟨I, τ, t⟩ := (inj T m v.V p G _).1 ((one_smul ℂˣ x).symm ▸ pt : m.w300491 v.V ((1 : ℂˣ) • x))
  obtain ⟨s', Φ', B⟩ := b 1 I τ t ((one_smul ℂˣ x).symm ▸ r')
  exact w425014 T m v.V p G _ _ _ _ _ _ A B L (w553964 N j A _ c l ty)
theorem w051536 (f670928 : w240050.w612598) (e2 : w240050.w348088) : w261354 := by
  intro _ w317680 w845117 w050328 _ inj roots w905775 w664603 w425014 w422961 tor w001105 _ _ t1 w553964 w977499 w199804 D C 𝔱 one
  obtain ⟨ρ⟩ := roots D 𝔱 one
  obtain ⟨T, o, m, is⟩ := w719260 w845117 C
  obtain ⟨x, w322294, r, h1, h2⟩ := w494009 inj w905775 w664603 w425014 tor t1 w553964 one ρ is
  obtain ⟨K, _, w609710, fx⟩ := w280832 is r
  obtain ⟨E, P, h3⟩ := w314679 f670928 e2 w317680 D
  have h := w675419 (w675419 (w675419 h1 h3) (w675419 (w001105.1 K ‹_›) w112969))
    (w675419 (w553964 D C 3 T o m three_pos dvd_rfl is).2.1 (w977499 D C 3 T o m three_pos dvd_rfl is))
  choose N₀ w314287 cm using fun g : T.G => w199804 D 3 _ three_pos dvd_rfl (w899098 m m g).factorial_pos one.2.1
  rw [← w322294] at h2 ⊢
  refine ⟨w423463 (w675419 h (w736680 (w336578 D.n (w314287 1)))) ?_, w157990 (w531484 (w575378 h) (w531484 h2 (w373280 K))) ?_⟩
  · rintro p v hp ⟨⟨⟨⟨⟨G, cp, pt⟩, i⟩, f, w042049⟩, w553964, mk⟩, al⟩ M a σ u F n
    obtain ⟨I, τ, t⟩ := (inj T m v.V p G _).1 pt
    obtain ⟨u', wf, -⟩ := (v674970 D (w964141 C) σ _ _ u n).1
    obtain ⟨A, l, L, w899098, -⟩ := w553964 _ 0 (w105710 hp (w722621 a al))
    have := (cm 1 p v 0 _ 0 _ u u' hp (by simp) (by simpa using w150567 D) (by rw [map_one]; exact w759140) w042049 wf (w317680 D C σ _ _ u n)).1 M a.1
      (w237743 P i w422961 is G cp mk (w793777 inj G t r) (by simpa using F) (fx σ (f σ (.inl F)) x w609710) n (w105710 hp (w722621 a al)) l L
        (w050328 T m v.V p G A L (w899098 rfl (w722621 a al))))
    exact ⟨by simpa using this, w086039 (n := D.n) ▸ w096414 P i⟩
  rintro p v hp ⟨⟨⟨⟨⟨G, cp, pt⟩, i⟩, f, w042049⟩, w553964, mk⟩, ⟨δ, ty, b, w368920⟩, sp⟩ M j a
  obtain ⟨I, τ, t⟩ := (inj T m v.V p G _).1 pt
  have key : ∀ e s g Φ k, w931005 m v.V (p ^ e) s g Φ x I τ → w940399 D D (p ^ k) (o.mat g) → Eqv p 3 (o.mat g) 1 →
      (∀ σ, w335949 v.V (p ^ e) σ → ∀ a ∈ K, σ a = a) → w007812 v C (o.pr x) (p ^ e) (o.mat g) M j := fun e s g Φ k B hk ev f σ u F n => by
    obtain ⟨u', wf, -⟩ := (v674970 D (w964141 C) σ _ _ u n).1
    obtain ⟨w, N₁, n1, w570428⟩ := Nat.exists_eq_pow_mul_and_not_dvd (w314287 g).ne' p hp.ne_one
    have c : ∀ (N : ℕ) j, N.Coprime p → w773707 v 3 (w899098 m m g).factorial N j (o.mat g) u := fun N j c =>
      let ⟨A, l, L, _⟩ := w553964 N j c; w237743 P i w422961 is G cp mk B F (fx σ (f σ F) x w609710) n c l L (w368920 N j A c l L)
    have := cm g p v w N₁ k _ u u' hp w570428 hk ev w042049 wf (w317680 D C σ _ _ u n)
    exact (w445694 P i hp (w977447 hp a) (w555095 n)).2 ⟨this.1 M (w977447 hp a) (c _ 0 (a.mul_left ((hp.coprime_iff_not_dvd.2 n1).symm))),
      this.2 (fun j => c 1 j (Nat.coprime_one_left p)) j⟩
  have w450000 := key 0 _ _ _ 0 (w793777 inj G t r) (by simpa using w150567 D) (by rw [map_one]; exact w759140) fun σ F =>
    f σ (.inl (by simpa using F))
  refine ⟨by simpa using w450000, fun δ' ty' => ?_⟩
  have cc := t1 D _ 𝔱 (w322294 ▸ one.1 : w524132 D (o.pr x) 𝔱)
  obtain rfl := (cc.2 p v 3 _ _ _ _ hp w042049 cc.1 cc.1 ty ty').2 dvd_rfl rfl
  obtain ⟨s, Φ, B⟩ := b 1 I τ (by rwa [one_smul]) (by rwa [one_smul])
  simpa using key 1 s δ Φ _ (by simpa using B) ty.1.choose_spec ty.2.2.1 fun σ F => f σ (.inr ⟨sp, by simpa using F⟩)

end w581521.w243304.Q
