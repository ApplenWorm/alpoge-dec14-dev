import P.M97992
import P.M31672

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w243304.Q
open Matrix w581521.L w581521.w397618 w581521.w397618.w534253
open w581521.w234091.v747052 (w418333 w096662)
open w581521.w234091 (w892880 w277309 w895498 w608540 w125699 w917721 w587449 w825642 w964141 v674970 w912113)
open w581521.w933418 (v921748 w940399 Eqv w932892 v261831 w524132 v083616 v159054 v836415 w015331 w605271 w467740)
variable {D : w063846} {p d M N j n : ℕ} {v : v921748 p} {V : ValuationSubring ℂ}
theorem w714008 {ℱ : ℕ → ℕ} (f670928 : w240050.w612598) (e2 : w240050.w348088) (w317680 : w234091.w001289) (en : w399838.M.w612598 ℱ) {D : w063846} {R₀} (s₀ : w399838.w224615 D R₀) : ∃ E, w071842 D E ∧ w399838.M.w912200 (ℱ R₀) fun _ v => w996845 v E := by
  obtain ⟨e, w140793, al, cm, -⟩ := f670928 D
  obtain ⟨sq, w986238, -⟩ := e2 D e w140793
  let r := Complex.ofRealHom.mapMatrix (m := Fin D.n)
  have w382967 : ∀ y, r e *ᵥ v337716 y = v337716 (e *ᵥ y) := fun y => funext fun i => (Complex.ofRealHom.map_mulVec e y i).symm
  replace w986238 : ∀ x, r e * ad D.L ℂ x = ad D.L ℂ (r e *ᵥ x) ∧ ad D.L ℂ x * r e = ad D.L ℂ (r e *ᵥ x) := w986238
  obtain ⟨k, a, Z, a1, w617143, w020316⟩ := (en D R₀ e s₀ w140793).2
  replace w020316 : r e = ∑ i, a i • v083616 (w277309 (Z i)) := w020316
  refine ⟨1 - r e, ⟨fun x => ?_, by rw [sub_mul, one_mul, mul_sub, mul_one, ← map_mul, sq, sub_self, sub_zero], fun d α h => ?_⟩,
    w399838.M.w423463 (w399838.M.w376479 fun i => w399838.M.w288929 (a1 i)) fun p v _ h => ⟨sub_mem (one_mem _) (by
      rw [w020316]; exact sum_mem fun i _ => w599955.2 fun s t => mul_mem (h i) (w599955.1 (w731417 _) s t)), fun C σ y y' u j N m w314287 c => ?_⟩⟩
  · rw [sub_mulVec, one_mulVec, sub_eq_self]
    refine ⟨fun h => w128633 D.mem (Matrix.ext_of_mulVec_single fun i => ?_), fun h y t => by
      rw [w063846.w046811, ← w140793.1 y t, ← w382967, ← (w986238 _).2, ← mulVec_mulVec, h, mulVec_zero]⟩
    rw [← (w986238 x).2, ← mulVec_mulVec, show (Pi.single i 1 : w295602 D.n ℂ) = v337716 (Pi.single i 1) from
      funext fun s => by simp [v337716, Pi.single_apply, apply_ite], w382967, zero_mulVec]
    refine Submodule.span_induction (p := fun w _ => ad D.L ℂ x *ᵥ v337716 w = 0) (fun y t => by rw [w605519, neg_eq_zero]; exact h y t)
      (by rw [show v337716 0 = 0 from funext fun _ => Complex.ofReal_zero, mulVec_zero]) (fun w w' _ _ a b => by
        rw [show v337716 (w + w') = v337716 w + v337716 w' from funext fun _ => Complex.ofReal_add _ _, mulVec_add, a, b, add_zero]) (fun c w _ a => by
        rw [show v337716 (c • w) = (c : ℂ) • v337716 w from funext fun _ => Complex.ofReal_mul _ _, mulVec_smul, a, smul_zero]) (w140793.2 _).1
  · obtain ⟨β, -, -, b⟩ := w790773 h
    have := congrArg r (cm (w343542 α) ⟨⟨isUnit_det_of_right_inverse ((w932100 α β).symm.trans (by rw [b]; exact w261683)),
      w883293 (Rat.castHom ℝ) h.2.1.1⟩, h.2.1.2⟩)
    rw [map_mul, map_mul, show r (w343542 α) = v083616 α from Matrix.ext fun i j => Complex.ofReal_ratCast _] at this
    rw [mul_sub, sub_mul, this, mul_one, one_mul]
  · rw [mul_sub, sub_mul, mul_one, one_mul, sub_sub_sub_cancel_left, w020316, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_induction _ (w806956 v j) (fun _ _ => w806956.add) w431391 fun i _ => ((w486065 (w825642 c (w125699
      (w317680 D C σ y y' u m _ (w617143 i) N w314287)))).v153197 (B := a i • 1) (w599955.2 fun s t => mul_mem (h i) (w599955.1 (one_mem _) s t))).v376620 ?_
    rw [w418333, w418333, w728465, w728465, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, one_mul, smul_sub]
end w581521.w243304.Q
namespace w581521.w243304.Q
open Matrix w581521.L w581521.w397618 w581521.w397618.w534253 w581521.w397618.w534253.w558391 w581521.v169275
open w581521.w243304.P hiding v836415
open w581521.w234091.v747052 (w418333 w096662)
open w581521.w234091 (w892880 w277309 w895498 w608540 w125699 w917721 w587449 w825642 w964141 v674970 w912113)
open w581521.w933418 (v921748 w940399 Eqv w932892 v261831 w524132 v083616 v159054 v836415 w015331 w605271 w467740)
variable {D : w063846} {p d M N j e : ℕ} {v : v921748 p} {V : ValuationSubring ℂ} {C : D.v410370} {T : w534253} {o : w057085 T D} {m : T.w558391} {g g' : T.G}
  {γ γ' : w473129 D.n} {A : Subgroup T.G} {x x' : T.X} {σ : ℂ ≃+* ℂ} {u : ℕ → w427199 D.n ℤ} {E : w427199 D.n ℂ} {c y y' : w295602 D.n ℝ} {𝔱 : w508236 D.n}
theorem w075289 {S R} (z₀ : w399838.M.Z S R o C 3 m) (σ : ℂ ≃+* ℂ) (f : ∀ a ∈ w399838.M.w976467 R, σ a = a) (x' : T.X) (k : m.v542217 (w399838.M.w976467 R) x') : w256086 C o m x' σ :=
  ⟨fun i => f _ (k i), fun y y' u n => by
    simpa only [w696799, w221738, Matrix.one_mul, Matrix.mul_one] using z₀.w083164 σ y y' u f n (C.wf _ _ _ _ n).2.2.1⟩
theorem w021130 {ℱ : ℕ → ℕ} {S : w911996} (w983202 : w399838.w265480 ℱ) (inj : w256031) (w664603 : w517581) (w425014 : w379299) (t1 : w873909) (w905775 : w399838.M.w790561 ℱ S) (tor : w399838.M.w804198 ℱ) (w553964 : w399838.M.w256755 ℱ S) {ρ : w816339 D 𝔱} {R}
    (w398963 : w399838.M.w452652 ρ R) (z₀ : w399838.M.Z S R o C 3 m) : ∃ x, o.pr x = D.y₀ ∧ w399838.M.w220291 m (ℱ R) x ∧ (w399838.M.w912200 (ℱ R) fun p v => w161820 m v.V p ∧ m.w388782 v.V ∧ m.w300491 v.V x) ∧
      w399838.M.w053045 (ℱ (ℱ (ℱ R))) fun p v => ∃ δ, w568236 v D.y₀ 𝔱 (o.mat δ) ∧ (∀ (t : ℂˣ) I τ, w082618 m v.V (t • x) I τ → m.v542217 w340002 (t • x) →
        ∃ s Φ, w931005 m v.V p s δ Φ (t • x) I τ) ∧ ∀ (N : ℕ) j A, N.Coprime p → w794411 v o (3 * N) j A → v080436 m A → m.w862183 v.V A := by
  have one := w398963.1
  have := w983202.v157470 z₀.sd.1
  obtain ⟨d, x, _, d0, w322294, xs, h⟩ := w905775 D 𝔱 ρ C 3 T o m R w398963 z₀
  have r' := xs.v343061
  refine ⟨x, w322294, xs, w399838.M.w423463 (w399838.M.w736680 h) fun _ _ _ a => ⟨a.1, a.2.1, a.2.2.1⟩, w399838.M.w157990 (w399838.M.w531484 (w399838.M.w531484 (w399838.M.w373280 (ℱ R))
    (tor D _ 𝔱 (3 * d) (ℱ (ℱ R)) (w398963.w774495 z₀.sd).up (by positivity) (w983202.mul _))) (w399838.M.w575378 (w399838.M.w675419 (w399838.M.w675419 (w399838.M.w736680 h) w399838.M.w112969)
      ((w553964 D C 3 T o m R z₀).2.2 _ 𝔱 (w398963.w774495 z₀.sd))))) ?_⟩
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
theorem w692886 {ℱ : ℕ → ℕ} {S : w911996} (w983202 : w399838.w265480 ℱ) (f670928 : w240050.w612598) (e2 : w240050.w348088) (w317680 : w234091.w001289) (w050328 : w701186.w193571) (inj : w256031) (w664603 : w517581) (w425014 : w379299) (w422961 : w065527) (t1 : w873909)
    (w199804 : w667309) (en : w399838.M.w612598 ℱ) (w845117 : w399838.M.w415626 ℱ S) (roots : w399838.M.w057177 ℱ) (w905775 : w399838.M.w790561 ℱ S) (tor : w399838.M.w804198 ℱ) (w001105 : w399838.M.w453791 ℱ) (w553964 : w399838.M.w256755 ℱ S)
    (w977499 : w399838.M.w692771 ℱ S) (cn : w399838.M.w667309 ℱ) : w399838.M.w579120 (w399838.w733626 ℱ) S := by
  intro D C 𝔱 R one e₀ w007793
  have := w983202.v157470 w007793.1.1
  have := w007793.1.2.1.1
  obtain ⟨ρ, w398963⟩ := roots D 𝔱 R one w007793
  obtain ⟨T, o, m, z₀⟩ := w845117.w731930 e₀ w007793.1 w399838.M.w043570
  have is := z₀.is
  obtain ⟨x, w322294, xs, h1, h2⟩ := w021130 w983202 inj w664603 w425014 t1 w905775 tor w553964 w398963 z₀
  have r := xs.v343061
  have w609710 : m.v542217 (w399838.M.w976467 (ℱ (ℱ R))) x := xs.w091031
  have fx := w075289 (R := (ℱ (ℱ R))) z₀.up
  obtain ⟨E, P, h3⟩ := w714008 f670928 e2 w317680 en w007793.1
  have h := w399838.M.w675419 (w399838.M.w675419 (w399838.M.w675419 h1 h3) (w399838.M.w675419 (w001105.v817048 (ℱ (ℱ R))) w399838.M.w112969)) (w399838.M.w675419 (w553964 D C 3 T o m _ z₀).2.1 (w977499 D C 3 T o m _ z₀))
  choose N₀ w314287 cm using fun g : T.G => w199804 D 3 _ three_pos dvd_rfl (w899098 m m g).factorial_pos one.2.1
  obtain ⟨N₁, _, w966260, c1⟩ := cn D 3 R w007793.1 w399838.M.w043570 one.2.1
  have w674330 : (w899098 m m 1).factorial = 1 := by
    rw [w899098, map_one, show m.Γ.comap (1 : MulAut T.G).toMonoidHom = m.Γ from rfl, Subgroup.relIndex_self]; rfl
  rw [← w322294] at h2 ⊢
  refine ⟨w399838.M.w423463 (w399838.M.w675419 h (w399838.M.w736680 (w399838.M.w336578 w983202 (ℱ R) D.n w966260))) ?_, w399838.M.w157990 (w399838.M.w531484 (w399838.M.w575378 h) (w399838.M.w531484 h2 (w399838.M.w373280 (ℱ (ℱ R))))) ?_⟩
  · rintro p v hp ⟨⟨⟨⟨⟨G, cp, pt⟩, i⟩, f, w042049⟩, w553964, mk⟩, al⟩ M a σ u F n
    obtain ⟨I, τ, t⟩ := (inj T m v.V p G _).1 pt
    obtain ⟨u', wf, -⟩ := (v674970 D (w964141 C) σ _ _ u n).1
    obtain ⟨A, l, L, w899098, -⟩ := w553964 _ 0 (w105710 hp (w722621 a al))
    have := (c1 p v 0 _ 0 _ u u' hp (by simp) (by simpa using w150567 D) (by rw [map_one]; exact w759140) w042049 wf (w317680 D C σ _ _ u n)).1 M a.1
      (w674330.subst (motive := fun e => w773707 v 3 e (M * N₁) 0 (o.mat 1) u) <| w237743 P i w422961 is G cp mk (w793777 inj G t r) (by simpa using F) (fx σ (f σ (.inl F)) x w609710) n (w105710 hp (w722621 a al)) l L
        (w050328 T m v.V p G A L (w899098 rfl (w722621 a al))))
    exact ⟨by simpa using this, w086039 (n := D.n) ▸ w096414 P i⟩
  rintro p v hp ⟨⟨⟨⟨⟨G, cp, pt⟩, i⟩, f, w042049⟩, w553964, mk⟩, ⟨δ, ty, b, w368920⟩, sp⟩ M j a
  obtain ⟨I, τ, t⟩ := (inj T m v.V p G _).1 pt
  have key : ∀ e s g Φ k, w931005 m v.V (p ^ e) s g Φ x I τ → w940399 D D (p ^ k) (o.mat g) → Eqv p 3 (o.mat g) 1 →
      (∀ σ, w335949 v.V (p ^ e) σ → ∀ a ∈ w399838.M.w976467 (ℱ (ℱ R)), σ a = a) → w007812 v C (o.pr x) (p ^ e) (o.mat g) M j := fun e s g Φ k B hk ev f σ u F n => by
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
namespace w581521.w243304.Q
open Matrix w581521.L w581521.w397618 w581521.w397618.w534253 w581521.w397618.w534253.w558391 w581521.v169275
open w581521.w243304.P hiding v836415
open w581521.w234091.v747052 (w418333 w096662)
open w581521.w234091 (w892880 w277309 w895498 w608540 w125699 w917721 w587449 w825642 w964141 v674970 w912113)
open w581521.w933418 (v921748 w940399 Eqv w932892 v261831 w524132 v083616 v159054 v836415 w015331 w605271 w467740)
variable {D : w063846} {p d M N j e : ℕ} {v : v921748 p} {V : ValuationSubring ℂ} {C : D.v410370} {T : w534253} {o : w057085 T D} {m : T.w558391} {g g' : T.G}
  {γ γ' : w473129 D.n} {A : Subgroup T.G} {x x' : T.X} {σ : ℂ ≃+* ℂ} {u : ℕ → w427199 D.n ℤ} {E : w427199 D.n ℂ} {c y y' : w295602 D.n ℝ} {𝔱 : w508236 D.n}
open w581521.w933418 (w151962 w581013 w733139 w838313)
theorem w320543 {ℱ : ℕ → ℕ} {S : w911996} (w983202 : w399838.w265480 ℱ) (f670928 : w240050.w612598) (e2 : w240050.w348088) (w317680 : w234091.w001289) (en : w399838.M.w612598 ℱ) (w774495 : w399838.M.w363655 ℱ S) (w553964 : w399838.M.w256755 ℱ S) (mk : w399838.M.w692771 ℱ S) {R}
    (z₀ : w399838.M.Z S R o C 3 m) : ∃ E, w399838.M.w912200 (ℱ R) fun _ v => w820043 C o m E v := by
  obtain ⟨-, -, is, _, _⟩ := z₀.w570199
  have := w983202.v157470 z₀.sd.1
  obtain ⟨E, P, h⟩ := w714008 f670928 e2 w317680 en z₀.sd
  exact ⟨E, w399838.M.w423463 (w399838.M.w675419 (w399838.M.w675419 (w399838.M.w675419 h (w399838.M.w736680 (w399838.M.w336578 w983202 R D.n three_pos))) (w774495 D C 3 T o m R z₀).2)
    (w399838.M.w675419 (w553964 D C 3 T o m R z₀).2.1 (mk D C 3 T o m R z₀))) fun _ _ _ ⟨⟨⟨a, b⟩, c⟩, d, e⟩ =>
      ⟨is, P, a, c.1, b, e, fun N j A r s t => (c.2.2.2.2 N j A r s t).imp_right And.left, c.2.1, d⟩⟩
theorem w252324 {ℱ : ℕ → ℕ} {S : w911996} (w983202 : w399838.w265480 ℱ) (w331580 : w399838.M.w453791 ℱ) (w249014 : w399838.M.w481760 ℱ S) {R} (z₀ : w399838.M.Z S R o C 3 m) (xs : w399838.M.w220291 m R x) (cm : D.w296332 (o.pr x))
    (cs : w399838.w436018 ℝ R (o.pr x)) : (w399838.M.w912200 (ℱ (ℱ R)) fun _ v => ∀ σ, w335949 v.V 1 σ → w610166 C o m x σ) ∧ w399838.M.w053045 (ℱ (ℱ R)) fun p v => ∀ σ, w335949 v.V p σ → w610166 C o m x σ := by
  have := w983202.v157470 z₀.sd.1
  have w609710 : m.v542217 (w399838.M.w976467 (ℱ R)) x := xs.w091031
  have k : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ w399838.M.w976467 (ℱ R), σ a = a) → w610166 C o m x σ := fun σ f => by
    have a := w249014.at z₀.eq z₀.sd z₀.v836415 cm cs σ f
    have b := w075289 z₀.up σ f
    refine ⟨a.1, a.2.1, b x w609710, fun x' i q z => b x' fun l => ?_⟩
    obtain ⟨t, rfl⟩ := (o.im.2 _ _).1 q.symm
    have w := fun l => (m.w617143 l t x).trans (congrArg (· * _) (pow_one _))
    exact (w l).symm.subst (motive := (· ∈ w399838.M.w976467 (ℱ R))) (mul_mem (eq_inv_of_mul_eq_one_left ((w i).symm.trans z) ▸ inv_mem (w609710 i)) (w609710 l))
  exact ⟨w399838.M.w423463 (w331580.v817048 (ℱ R)) fun _ _ _ f σ F => k σ (f σ (.inl F)),
    w399838.M.w157990 (w399838.M.w531484 (w399838.M.w575378 (w331580.v817048 (ℱ R))) (w399838.M.w373280 (ℱ R))) fun _ _ _ f σ F => k σ (f.1 σ (.inr ⟨f.2, F⟩))⟩
theorem w772253 {ℱ : ℕ → ℕ} {S : w911996} (w983202 : w399838.w265480 ℱ) (f670928 : w240050.w612598) (e2 : w240050.w348088) (w317680 : w234091.w001289) (w050328 : w701186.w193571) (inj : w256031) (w430715 : w348657) (w828618 : w051211) (w124499 : w778952) (w072722 : w909851) (en : w399838.M.w612598 ℱ)
    (al : w399838.M.w588762 ℱ S) (w845117 : w399838.M.w415626 ℱ S) (w774495 : w399838.M.w363655 ℱ S) (w331580 : w399838.M.w453791 ℱ) (w249014 : w399838.M.w481760 ℱ S) (w553964 : w399838.M.w256755 ℱ S) (mk : w399838.M.w692771 ℱ S) (rec : w399838.M.w220669 ℱ S)
    (w374330 : w399838.M.w828008 ℱ S) (w895915 : w399838.M.w557007 ℱ S) : w399838.M.w142180 (w399838.w733626 ℱ) S := by
  intro D c 𝔱 R w007793
  have := w983202.v157470 w007793.1.1
  have w641148 := w007793.2.1
  obtain ⟨T, o, m, z₀⟩ := w845117.w731930 rfl w007793.1 w399838.M.w043570
  have is := z₀.is
  obtain ⟨x, rfl, xs⟩ := (w774495 D _ 3 T o m _ z₀).1 c (w072722 D c 𝔱 w641148).1 (w399838.M.w763140 w007793.2.2.1)
  have r := xs.v343061
  obtain ⟨E, ev⟩ := w320543 w983202 f670928 e2 w317680 en w774495 w553964 mk z₀
  have h := w399838.M.w675419 (w399838.M.w675419 ev (w399838.M.w736680 xs.v749107)) (w252324 w983202 w331580 w249014 z₀.up xs (w072722 D _ 𝔱 w641148).1 (w399838.M.w763140 w007793.2.2.1)).1
  obtain ⟨⟨r1, r2⟩, -⟩ := rec D (S.C D) _ 𝔱 R rfl w007793
  refine ⟨w399838.M.w423463 (w399838.M.w675419 h r1) ?_, w399838.M.w157990 (w399838.M.w531484 (w399838.M.w531484 r2 (w895915 D _ 𝔱 3 T o m _ w007793.up z₀))
    (w399838.M.w575378 (w399838.M.w675419 h (w399838.M.w675419 (w374330 D _ 3 T o m _ z₀) (w399838.M.w663470 al rfl w007793.1))))) ?_⟩
  · rintro p v hp ⟨⟨⟨ev, pt⟩, fx⟩, rc⟩ M a
    obtain ⟨A, l, L, w899098, -⟩ := ev.w553964 M 0 (w105710 hp a)
    exact w178477 inj w430715 w828618 w124499 ev r pt fx (rc _ (w722621 ev.w042049 a)) (w105710 hp a) l L (w050328 T m v.V p ev.G A L (w899098 rfl a))
  rintro p v hp ⟨⟨rc, w368920⟩, ⟨⟨ev, pt⟩, fx⟩, w374330, w236842⟩ M j k
  obtain ⟨A, l, L, -, le⟩ := ev.w553964 M j k
  have w427540 := ev.w774495 M j A k l (w368920 M j A k l)
  refine ⟨w427540.1, w178477 inj w430715 w828618 w124499 ev r pt fx (rc _ j ((w105710 hp ev.w042049).mul_left k)).1 k l L (w368920 M j A k l),
    fun d k' α y y' hk sp => ?_⟩
  obtain ⟨η, rfl⟩ := (o.inj.2 α).2 ⟨d, hk⟩
  obtain ⟨z, rfl⟩ := o.im.1.ge sp.choose_spec.1.1
  obtain ⟨z', rfl⟩ := o.im.1.ge sp.choose_spec.2.1.1
  have w475049 := k.mul_left (k'.pow_left 2)
  obtain ⟨A', l', -⟩ := ev.w553964 _ j w475049
  obtain ⟨t, t', cg⟩ := ((ev.w774495 _ j A' w475049 l' (w368920 _ j A' w475049 l')).2 z z').1 (mul_assoc 3 M _ ▸ sp)
  have iso := (w374330 w236842 d k' (.inr fun N => w368920 N 0) η hk η (Subgroup.mem_zpowers η)).1
  rw [← o.eqv, ← o.eqv]
  refine (w427540.2 _ _).2 ⟨t, t', T.w067924 η t z ▸ T.w067924 η t' z' ▸ ⟨(iso.2 _).2 cg.1, (iso.2 _).2 cg.2.1, fun f h => ?_⟩⟩
  simpa only [w001073, inv_inv] using cg.2.2 (T.ρ η⁻¹ f) (m.w708764.2 ⟨fun a q => by
    rw [← w735624, show a * η⁻¹ = η⁻¹ * (η * a * η⁻¹) by group, w735624,
      (m.w708764.1 h).1 (η * a * η⁻¹) (le d η A' k' hk ((mul_assoc 3 M _).symm ▸ l') q)],
    (m.w708764.1 ((iso.1 _).1 ((v074746 η f).symm ▸ w046100 bot_le h))).2⟩)
theorem w690671 {ℱ : ℕ → ℕ} {S : w911996} (w983202 : w399838.w265480 ℱ) (f670928 : w240050.w612598) (e2 : w240050.w348088) (w317680 : w234091.w001289) (w828618 : w051211) (w124499 : w778952) (w072722 : w909851) (en : w399838.M.w612598 ℱ) (w774495 : w399838.M.w363655 ℱ S) (w331580 : w399838.M.w453791 ℱ) (w249014 : w399838.M.w481760 ℱ S)
    (w553964 : w399838.M.w256755 ℱ S) (mk : w399838.M.w692771 ℱ S) (rec : w399838.M.w220669 ℱ S) (w895915 : w399838.M.w557007 ℱ S) : w399838.M.w944551 (w399838.w733626 ℱ) S := by
  rintro D c 𝔱 _ T o m R w007793 z₀ rfl
  obtain ⟨M0, w654583, is, -⟩ := z₀.w570199
  have := w983202.v157470 w007793.1.1
  have w641148 := w007793.2.1
  obtain ⟨x₀, rfl, xs⟩ := (w774495 D _ 3 T o m R z₀).1 c (w072722 D c 𝔱 w641148).1 w007793.2.2.1
  have r := xs.v343061
  obtain ⟨E, ev⟩ := w320543 w983202 f670928 e2 w317680 en w774495 w553964 mk z₀
  refine w399838.M.w157990 (w399838.M.w531484 (w399838.M.w531484 (rec D (S.C D) _ 𝔱 R rfl w007793).1.2 (w895915 D _ 𝔱 3 T o m R w007793 z₀))
    (w399838.M.w531484 (w399838.M.w575378 ev) (w252324 w983202 w331580 w249014 z₀.up xs (w072722 D _ 𝔱 w641148).1 (w399838.M.w763140 w007793.2.2.1)).2)) ?_
  rintro p v hp ⟨⟨rc, w368920⟩, ev, fx⟩ s δ Φ x I τ w y ty w322294 w617143 B W pt h
  have op := (T.up _ m.op.1).2.1 _ (w170906 m.op.1 δ)
  obtain ⟨g, a, k⟩ := w747290 w828618 ev.G W.1 op pt
  refine ⟨g, a, let ⟨η, b, on⟩ := k _ op; ⟨pt.smul a, fun f q l => by
    rw [← T.w231077 η, (m.w708764.1 q).1 η b, ← mul_smul]; exact on.2 f q l⟩, fun σ y' u F n M j c => ?_⟩
  obtain ⟨A, l, L, -⟩ := ev.w553964 M j c
  obtain ⟨η, b, on⟩ := k _ ((T.up _ L.1).2.1 _ (w170906 L.1 δ))
  have le : A ⊓ w391106 δ A ≤ m.Γ ⊓ w391106 δ m.Γ := inf_le_inf L.2.1 (Subgroup.comap_mono L.2.1)
  obtain ⟨p1, ε, e1, e2, w694113⟩ := h _ (mul_mem b.1 a) (w927731 le on)
  obtain ⟨γ, d, d'⟩ := (w160604 is).1 (mul_mem b.1 a)
  obtain ⟨γ', f, f'⟩ := (w160604 is (g := δ * η * δ⁻¹)).1 b.2
  have F' : w335949 v.V p σ := fun a h _ => F a h
  obtain ⟨β, q, sp, w412269⟩ := w865992 (e := 1) w124499 ev (by simpa using B) W (by simpa using F') ((fx σ F').2.2.2 x _ w322294 w617143) (w322294 ▸ (fx σ F').2.1)
    (by simpa [w322294] using (rc _ j ((w105710 hp ev.w042049).mul_left c)).2 _ ty) c l L (w368920 M j A c l) le_rfl d (w019438 d' y) on p1
    ⟨ε, w046100 le e1, e2, fun i => w046100 le (w694113 i)⟩ (fun f h => by simpa using F _ (w263381 on.1.1 h)) n
  rw [show w277309 β.1 * o.mat δ * w277309 γ.1 = w277309 (β * γ').1 * o.mat (δ * g) by
    rw [Units.val_mul, w418333, ← d', ← f', mul_assoc, mul_assoc, ← map_mul, ← map_mul]; congr 2; group] at sp w412269
  exact ⟨_, mul_mem q f, by rwa [← w149260, ← w354353], (w445694 ev.P ev.i hp (Nat.mul_pos three_pos (w977447 hp c)) (w555095 n)).1 w412269⟩
end w581521.w243304.Q
namespace w581521.w243304.Q
open Matrix w581521.L w581521.w397618 w581521.w397618.w534253 w581521.w397618.w534253.w558391 w581521.v169275
open w581521.w243304.P hiding v836415
open w581521.w234091.v747052 (w418333 w096662)
open w581521.w234091 (w892880 w277309 w895498 w608540 w125699 w917721 w587449 w825642 w964141 v674970 w912113)
open w581521.w933418 (v921748 w940399 Eqv w932892 v261831 w524132 v083616 v159054 v836415 w015331 w605271 w467740)
variable {D : w063846} {p d M N j e : ℕ} {v : v921748 p} {V : ValuationSubring ℂ} {C : D.v410370} {T : w534253} {o : w057085 T D} {m : T.w558391} {g g' : T.G}
  {γ γ' : w473129 D.n} {A : Subgroup T.G} {x x' : T.X} {σ : ℂ ≃+* ℂ} {u : ℕ → w427199 D.n ℤ} {E : w427199 D.n ℂ} {c y y' : w295602 D.n ℝ} {𝔱 : w508236 D.n}
theorem w171616 {ℱ : ℕ → ℕ} {S : w911996} (w983202 : w399838.w265480 ℱ) (f670928 : w240050.w612598) (e2 : w240050.w348088) (w317680 : w234091.w001289) (inj : w256031) (w430715 : w348657) (w072722 : w909851) (t1 : w873909) (en : w399838.M.w612598 ℱ) (w845117 : w399838.M.w415626 ℱ S)
    (tor : w399838.M.w804198 ℱ) (w893470 : w399838.M.w240465 ℱ S) (w774495 : w399838.M.w363655 ℱ S) (w331580 : w399838.M.w453791 ℱ) (w249014 : w399838.M.w481760 ℱ S) (rec : w399838.M.w220669 ℱ S) (w697842 : w399838.M.w241131 ℱ S) (w283685 : w399838.M.v692238 ℱ S)
    (w767693 : w399838.M.w142180 ℱ S) (w142727 : w399838.M.w944551 ℱ S) : w399838.M.w701698 (w399838.w733626 ℱ) S := by
  intro D c 𝔱 R w007793 m₀ m0' w222759
  have := w983202.v157470 w007793.1.1
  have w641148 := w007793.2.1
  obtain ⟨T, o, m, z₀⟩ := w845117.w731930 rfl w007793.1 w399838.M.w043570
  have is := z₀.is
  obtain ⟨w747348, w583709⟩ := w774495 D _ 3 T o m _ z₀
  obtain ⟨x, rfl, xs⟩ := w747348 c (w072722 D c 𝔱 w641148).1 (w399838.M.w763140 w007793.2.2.1)
  have r := xs.v343061
  obtain ⟨E, P, w165243⟩ := w714008 f670928 e2 w317680 en w007793.1
  obtain ⟨f1, f2⟩ := w252324 w983202 w331580 w249014 z₀.up xs (w072722 D _ 𝔱 w641148).1 (w399838.M.w763140 w007793.2.2.1)
  have rc := rec D (S.C D) _ 𝔱 R rfl w007793
  refine ⟨w399838.M.w270510 (w767693 D _ 𝔱 R w007793).1, w399838.M.w204748 (w399838.M.w531484 (w283685 D _ 𝔱 R w007793 m₀ m0' w222759) (w697842 D _ 𝔱 3 T o m _ w007793.up z₀)) fun l _ lp _ ⟨d1, d2⟩ => ?_⟩
  have := w983202.v157470 (show 65536 ≤ l by omega)
  refine w399838.M.w157990 (w399838.M.w531484 (w399838.M.w531484 (w399838.M.w531484 (w399838.M.w531484 d1 (tor D _ 𝔱 (3 * m₀) (ℱ R) w007793.up
      (by positivity) (w983202.mul _))) (w399838.M.w531484 (w767693 D _ 𝔱 R w007793).2 (w142727 D _ 𝔱 3 T o m _ w007793.up z₀ rfl)))
      (w399838.M.w531484 (w399838.M.w531484 rc.1.2 rc.2) (w399838.M.w531484 f2 (w893470 D _ 3 T o m (ℱ l) z₀.up _ 𝔱 l w007793.up rc.up lp (by omega) d2))))
      (w399838.M.w575378 (w399838.M.w675419 (w399838.M.w675419 (w399838.M.w675419 w583709 w165243) (w399838.M.w330143 three_pos)) (w399838.M.w675419 f1 (w399838.M.w736680 xs.v749107))))) ?_
  rintro p v hp ⟨⟨⟨⟨w807418, tr⟩, w731930, fr⟩, ⟨rc, w097175⟩, f2, w910061⟩, ⟨⟨⟨G, w583643, -, w462446, -⟩, i⟩, w042049⟩, f1, pt⟩
  obtain ⟨δ', ty⟩ := tr _ (t1 D _ 𝔱 w641148).1
  obtain ⟨δ, rfl⟩ := (o.inj.2 δ').2 ⟨_, ty.1.choose_spec⟩
  have ty' : w568236 v (o.pr x) 𝔱 (o.mat δ) := w715470 (Dvd.intro _ rfl) ty
  obtain ⟨I, τ₀, c₀⟩ := (inj T m v.V p G _).1 pt
  have w617143 := (w680404 G c₀).2
  have z0 : T.ev x (m.z (I 0)) ≠ 0 := fun z => by simp [z] at w617143
  have q : ∀ l, T.ev ((Units.mk0 _ z0)⁻¹ • x) (m.z l) = (T.ev x (m.z (I 0)))⁻¹ * T.ev x (m.z l) := fun l => (m.w617143 l _ x).trans (by simp)
  obtain ⟨τ, c⟩ := w818590 c₀ (t := (Units.mk0 _ z0)⁻¹) (by simp [w617143])
  obtain ⟨s, Φ, B, h⟩ := w910061 δ _ I τ ty' (w782745 _ x) (fun l => q l ▸ mul_mem (inv_mem (r _)) (r l)) c
  obtain ⟨w, W⟩ := w430715 T m v.V p G _ I τ c
  obtain ⟨j, f, w427552, fd, w085608, h⟩ := h w W
  obtain ⟨k, H, H1, H2⟩ := (w462446 rfl).2 j f w427552 fd
  have w379032 : ∀ {σ}, v.w521768 σ → w335949 v.V 1 σ := fun F a h _ => by rw [pow_one]; exact F a h
  refine ⟨_, ⟨ty, fun h a b => tr h ⟨a, b⟩, fun σ F => (F.elim (fun F => f2 σ fun a h _ => F a h) fun F => f1 σ (w379032 F)).imp_right And.left,
    w807418.1, w731930, ⟨fun σ y' u F n M j a => ?_, k, H, H1, w782745 _ x ▸ (H2 _ c.1).2 w085608, fun y un => ?_⟩, fun σ u π F => w097175 σ u π (w379032 F)⟩,
    w807418.2, (w462446 rfl).1⟩
  · obtain ⟨u₀, n₀⟩ := (f2 σ fun a h _ => F a h).2.1
    obtain ⟨β, b, rfl, e⟩ := w355095 n₀ n
    have M0 := Nat.mul_pos three_pos (w977447 hp a)
    obtain ⟨g, g1, g2⟩ := w072620 is b
    refine ⟨β, b, ?_, (w445694 P i hp M0 (w555095 n)).1 (w950208 P i (w340137 P i β.1 ((rc _ j (w042049.mul_left a)).2 _ ty' σ u₀ (fun a h _ => F a h) n₀))
      (w418333 β.1 _ ▸ w478941 P i (w125699 (e _ (Nat.mul_pos M0 (pow_pos hp.pos j))))))⟩
    rw [← w782745 (Units.mk0 _ z0)⁻¹ x, ← o.eqv, ← w782745 s, B.pb.2, ← w019438 g2]
    exact w359140 ((w583643 _).2 ⟨1, by rw [one_smul]; exact c.1.smul g1⟩)
  · obtain ⟨z, rfl⟩ := o.im.1.ge un.choose_spec.1.1
    obtain ⟨t, a⟩ := (w583643 z).1 ⟨_, un.choose_spec.1⟩
    rw [← w782745 t z] at un ⊢
    obtain ⟨g, g1, -, g2⟩ := fr s δ Φ _ I τ w _ ty' (w782745 _ x) (by rw [q, inv_mul_cancel₀ z0]) B W a fun g b =>
      h _ (by rw [← m.w887954 w427552 g b, T.w231077]; exact (H2 _ a).1 un)
    obtain ⟨γ, b, b'⟩ := (w160604 is).1 g1
    exact ⟨γ, b, by rwa [map_mul, b'] at g2⟩
end w581521.w243304.Q
namespace w581521.w243304.w463224
open Matrix w581521.L w581521.w397618 w581521.w397618.w534253 w581521.w397618.w534253.w558391 w581521.v169275 w581521.w243304.Q MvPowerSeries
open w581521.w243304.P hiding v836415
open w581521.w234091 (w277309 w608540 w125699 w964141)
open w581521.w933418 (v921748 w940399 Eqv v083616 v159054)
variable {D : w063846} {p d : ℕ} {V : ValuationSubring ℂ} {C : D.v410370} {T : w534253} {o : w057085 T D} {m : T.w558391} {g : T.G} {s : ℂˣ} {x : T.X}
  {Φ : w509195 T} {I : w529675 m} {τ : w213904 T} {σ : ℂ ≃+* ℂ} {u : ℕ → w427199 D.n ℤ}
theorem w385729 {ℱ : ℕ → ℕ} (w983202 : w399838.w265480 ℱ) {n R} {ι : Type} [Fintype ι] (e : Module.Basis ι ℂ (w295602 n ℂ)) (a : ∀ i j, w399838.w123946 R (e i j))
    (l : n ≤ R) (B : w399838.w524132 R) : ∃ N : ι → Fin n → ℂ, (∀ i b, w399838.w123946 (ℱ R) (N i b)) ∧ ∀ (Δ : w427199 n ℂ) a b, Δ a b = ∑ i, (Δ *ᵥ e i) a * N i b := by
  obtain ⟨N, -, h⟩ := w770778 e fun i j => w399838.M.w039467 (a i j)
  let ε := e.indexEquiv (Pi.basisFun ℂ (Fin n))
  refine ⟨N, fun i b => ε.symm_apply_apply i ▸ w983202.w543616 (E := of fun s t => e (ε.symm t) s) (E' := of fun t s => N (ε.symm t) s)
    (fun _ _ => a _ _) (mul_eq_one_comm.1 (Matrix.ext fun s t => ?_)) ((Fintype.card_fin n).trans_le l) B (ε i) b, h⟩
  rw [h 1 s t, Matrix.mul_apply, ← ε.symm.sum_comp]
  simp
theorem w326927 {ℱ : ℕ → ℕ} {S : w911996} (w983202 : w399838.w265480 ℱ) (m0 : w234091.v132643) (fn : w365847) (t1 : w700457) (w053627 : w701186.w785010) (w454723 : w681509) (inj : w256031) (tan : w719686) (w663136 : w158891)
    (w664603 : w517581) (w425014 : w379299) (w648953 : w878822) (w794109 : w566216) (w156744 : w513514) (w308860 : w563079) (w072722 : w909851) (w753228 : w873909) (w845117 : w399838.M.w415626 ℱ S) (w025910 : w399838.M.w057177 ℱ)
    (w905775 : w399838.M.w790561 ℱ S) (tor : w399838.M.w804198 ℱ) (w331580 : w399838.M.w453791 ℱ) (w249014 : w399838.M.w481760 ℱ S) (w553964 : w399838.M.w256755 ℱ S) (w966898 : w399838.M.w139888 ℱ) (rc : w399838.M.w579120 ℱ S) : w399838.M.w988264 (w399838.w733626 ℱ) S := by
  intro D C 𝔱 R one e₀ w007793
  have := w983202.v157470 w007793.1.1
  obtain ⟨ρ, w398963⟩ := w025910 D 𝔱 R one w007793
  obtain ⟨T, o, m, z₀⟩ := w845117.w731930 e₀ w007793.1 w399838.M.w043570
  have is := z₀.is
  obtain ⟨x, w322294, xs, h1, h2⟩ := w021130 w983202 inj w664603 w425014 w753228 w905775 tor w553964 w398963 z₀
  have r := xs.v343061
  have ae : ∀ i b, w399838.w123946 (ℱ R) (ρ.e i b) := fun i b => w398963.2.2.1 i (b, ())
  obtain ⟨N, w466947, hN⟩ := w385729 w983202 ρ.e ae z₀.sd.2.1.1 z₀.sd.1
  refine w399838.M.w157990 (w399838.M.w531484 (w399838.M.w531484 h2 (w399838.M.w531484 (rc D C 𝔱 R one e₀ w007793).2 (w966898 D 𝔱 R one w007793))) (w399838.M.w575378 (w399838.M.w675419 (w399838.M.w675419 h1 (w399838.M.w675419 w399838.M.w112969
    (w252324 w983202 w331580 w249014 z₀.up xs (w322294 ▸ (w072722 D _ 𝔱 one.1).1) (w322294 ▸ w399838.M.w763140 w007793.2.2.1)).1)) (w399838.M.w675419 (w553964 D C 3 T o m _ z₀).2.1
      (w399838.M.w376479 fun i => w399838.M.w376479 fun b => w399838.M.w675419 (w399838.M.w288929 (ae i b)) (w399838.M.w288929 (w466947 i b))))))) ?_
  rintro p v hp ⟨⟨⟨δ, ty, w059037, w368920⟩, rc, w966898⟩, ⟨⟨G, cp, pt⟩, w042049, fx⟩, w553964, w554971⟩ σ u π F n hπ a b
  obtain ⟨I, τ, c⟩ := (inj T m v.V p G x).1 pt
  have z0 := v.V.valuation.ne_zero_iff.1 ((w680404 G c).2 ▸ one_ne_zero)
  obtain ⟨τ, c⟩ := w818590 c (t := (Units.mk0 _ z0)⁻¹) (by simp [(w680404 G c).2])
  obtain ⟨s, Φ, B⟩ := w059037 _ I τ c fun i => (w395293 _ x i).symm.subst (motive := (· ∈ w340002)) (mul_mem (inv_mem (r _)) (r i))
  have z : T.ev ((Units.mk0 _ z0)⁻¹ • x) (m.z (I 0)) = 1 := (w395293 _ x _).trans (inv_mul_cancel₀ z0)
  have fx' := fun σ F => (fx σ F).2.2.2 _ _ (w782745 _ x) z
  have w254554 := (w782745 (Units.mk0 _ z0)⁻¹ x).trans w322294
  generalize (Units.mk0 _ z0)⁻¹ • x = y at *
  have u1 : ∀ σ u, w335949 v.V 1 σ → C.w180751 σ D.y₀ D.y₀ u → ∀ M : ℕ, M.Coprime p → w217210 M (u M) 1 := fun σ u F n M k =>
    w125699 (w666457 k (by simpa only [w086039, pow_zero, mul_one] using ((rc M 0 k).1 σ u F n).1))
  obtain ⟨w, tg, w482155⟩ := tan D 𝔱 ρ C 3 T o m one three_pos dvd_rfl is y w254554
  obtain ⟨P, w237790, eg⟩ := w648953 T m v.V p G y I τ w c z tg
  obtain ⟨s₁, l, e₁, -, f₁, d₁, cm⟩ := w482155 δ ty.2.1
  obtain rfl : s = s₁ := mul_inv_eq_one.1 (w091934 (m := m) (x := y) fun i => by rw [mul_smul, inv_smul_eq_iff.2 f₁.symm, B.pb.2])
  obtain ⟨i, hδ⟩ := ty.1
  obtain ⟨u', wf, -⟩ := (m0 D (w964141 C) σ _ _ u n).1
  obtain ⟨d, θ, W, k, hθ, w785716, q⟩ := w966898 u u' (2 * i + 1) wf (w991548 t1 one.1 n)
  obtain ⟨θ, rfl⟩ := (o.inj.2 θ).2 ⟨d, hθ⟩
  obtain ⟨s', l', e₂, -, f₂, d₂, -⟩ := w482155 θ w785716
  have al := (w587931 G c B.w219048.2 z f₂).2
  obtain ⟨Θ, pb⟩ := (w454723 T).2.2 s' θ al
  obtain ⟨A₁, -, L₁, -, j₁⟩ := w553964 1 0 (Nat.coprime_one_left p)
  obtain ⟨A, iA, L, -⟩ := w553964 _ 0 (k.pow_left 2)
  have E := w368920 _ 0 A (k.pow_left 2) iA L
  have le := fun η h => (j₁ d η A k h iA).trans (Subgroup.comap_mono L₁.2.1)
  have iso := w053627 T m m v.V p θ A A o.can.1 G G L.2.1 L.2.1 E E (le θ hθ) (fun a r => by simpa using le θ⁻¹ (w430251 hθ) r)
    fun x => iff_of_true (w115587 cp _) (w115587 cp _)
  have w583643 := (w663136 T m v.V p G A L.1 L.2.1 E).1 y I τ c
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have w457948 := w156744 T m v.V p G s δ Φ y I τ A π s' θ Θ σ B (v182749 fn w794109 w308860 is G B z fun σ F => ⟨fx' σ F,
      (fx σ F).2.1.imp fun u n => by rw [w322294] at n; exact ⟨w254554.symm ▸ n, u1 σ u F n⟩⟩) z (by
      have := congrArg det (eg s δ Φ _ B.pb.1 B.pb.2 (d₁ Φ B.pb.1))
      rw [det_mul, det_mul, mul_comm, mul_right_inj' w237790, det_diagonal] at this
      rw [det_smul, this, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib, map_prod]
      refine Finset.prod_eq_one fun j _ => ?_
      rw [map_mul, ty.2.2.2 _ 1 _ (ρ.e.ne_zero _) (by simpa using w132972 ρ (ρ.J _, 0)) (e₁ _), zpow_one, ← map_mul, inv_mul_cancel₀ p0, map_one])
    L.1 (le_inf L.2.1 (le θ hθ)) w583643 hπ pb f₂ (fun j => w583643 _ (by
      obtain ⟨j', t⟩ := w741062 ((iso.2 y).2 c.1)
      have := (v.V.valuation_le_one_iff _).2 (c.1.1 j')
      rw [← f₂, w395293, map_mul, t, mul_one, v.V.valuation_le_one_iff] at this
      refine m.w708764.2 ⟨w154429 (le θ hθ) (w995280 pb (m.w053239 j)), (m.w708764 (A := ⊥)).1 ?_ |>.2⟩
      rw [w091017 pb al]
      exact mul_mem (m.w152723 bot_le (m.w320738 this)) ((iso.1 _).1 (by rw [v074746]; exact m.w152723 bot_le (m.w643224 _ j)))))
    F (fx' σ F).1 fun a r => v477196 fn m0 is hp v w042049 (fx' σ F) (w254554.symm ▸ n) (u1 σ u F n) hδ hθ k (cm θ w785716) f₂ q ⟨L.2.1 r, le θ hθ r⟩
  have w942729 : ∀ {X : w427199 D.n ℂ}, w806956 v 1 X → ∀ a b, v.V.valuation (X a b) < 1 := by
    rintro _ ⟨X, t, rfl⟩ a b
    exact (map_mul _ _ _).trans_lt (mul_lt_one_of_lt_of_le (by rw [pow_one]; exact v.lt) ((v.V.valuation_le_one_iff _).2 (w599955.1 t a b)))
  rw [hN (_ - _) a b, ← inv_div (σ π)]
  refine v.V.valuation.map_sum_lt one_ne_zero fun j _ => (map_mul _ _ _).trans_lt (mul_lt_one_of_lt_of_le
    (fin ρ (g := v083616 (o.mat θ)) (g' := v083616 (o.mat θ⁻¹)) (fun i a => (w554971 i a).1) (w942729 ?_) (w883293 (Rat.castHom ℂ) hθ.2.1.1) (by rw [← w728465, w609579, w501138])
      (fun _ => w124237 w785716 (ρ.tor _)) e₂ (fun j => w991774 w237790 (eg s' θ Θ _ pb f₂ (d₂ Θ pb)) w457948 (j.cast o.can.2.symm)) ?_ (fun x t k a => ?_) j a)
    ((v.V.valuation_le_one_iff _).2 (w554971 j b).2))
  · have t : o.mat θ - w277309 (u (p ^ (2 * i + 1))) = (p : ℚ) • (((p ^ (2 * i) : ℕ) : ℚ) / d) • w277309 W := by
      rw [(eq_inv_smul_iff₀ (Nat.cast_ne_zero.2 hθ.1.ne')).2 q, smul_smul, smul_smul]; congr 1; push_cast; ring
    refine ((w486065 (show w217210 (p ^ 1) (u p) (u (p ^ (2 * i + 1))) by
      rw [pow_one]; exact w555095 n p _ (pow_pos hp.pos _) (dvd_pow_self p (2 * i).succ_ne_zero))).add
      (w806956.v480196 ⟨_, w603763 (w891789 hp k _) (w044465 W), ((congrArg v083616 t).trans (w315169 _ _)).trans (by rw [pow_one]; rfl)⟩)).v376620 ?_
    rw [w642257]; abel
  · refine (pow_eq_one_iff_of_nonneg zero_le (Nat.sub_ne_zero_of_lt hp.one_lt)).1 ?_
    rw [← map_pow, div_pow, ← map_pow, hπ, map_neg, map_natCast, div_self (neg_ne_zero.2 p0), map_one]
  · obtain ⟨w, r, e⟩ := ((rc 1 1 (Nat.coprime_one_left p)).1 σ u F n).2 x t k a
    rw [w642257, w501138, one_mul, pow_one, pow_one] at e
    exact (congrArg _ e).trans_lt ((map_mul _ _ _).trans_lt (mul_lt_one_of_lt_of_le v.lt ((v.V.valuation_le_one_iff _).2 r)))
end w581521.w243304.w463224
