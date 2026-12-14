import P.M09576

set_option autoImplicit false
noncomputable section
namespace w228282
open Matrix Complex w810138 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial Sum

theorem w163302 {κ : Type} {x y : κ → ℂ} (h : w478944 x y) (c k : κ) : y k / y c = x k / x c := by
  obtain ⟨s, hs, rfl⟩ := h
  simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hs]
theorem w854379 {κ : Type} {x y : κ → ℂ} (h : w478944 x y) {c : κ} (h0 : x c ≠ 0) : y c ≠ 0 := by
  obtain ⟨s, hs, rfl⟩ := h
  exact mul_ne_zero hs h0
theorem w909157 {A κ : Type} (θ : A → κ → ℂ) {c : κ} {a : A} (h0 : θ a c ≠ 0) : w478944 (θ a) (F.v343061 θ c a) :=
  ⟨_, inv_ne_zero h0, w949402 θ c a⟩
theorem w682469.v509008 {ι : Type} {K : Subfield ℂ} {f : (ι → ℂ) → ℂ} (h : w682469 K f) {x : ι → ℂ} (hx : ∀ i, x i ∈ K) : f x ∈ K := by
  obtain ⟨P, o, e⟩ := h
  rw [e, eval_eq]
  exact sum_mem fun m _ => mul_mem (o m) (prod_mem fun i _ => pow_mem (hx i) _)
theorem w409762 {n : Type} [Fintype n] [DecidableEq n] {E : Subfield ℂ} {σ A B : Matrix n n ℂ} (h : σ * B = A)
    (hd : B.det ≠ 0) (hA : ∀ i j, A i j ∈ E) (hB : ∀ i j, B i j ∈ E) (i j : n) : σ i j ∈ E := by
  let A' : Matrix n n E := Matrix.of fun i j => ⟨A i j, hA i j⟩
  let B' : Matrix n n E := Matrix.of fun i j => ⟨B i j, hB i j⟩
  have eA : E.subtype.mapMatrix A' = A := rfl
  have eB : E.subtype.mapMatrix B' = B := rfl
  have d' : B'.det ≠ 0 := fun e => hd (by rw [← eB, ← RingHom.map_det, e, map_zero])
  have e1 : B * E.subtype.mapMatrix B'⁻¹ = 1 := by rw [← eB, ← map_mul, mul_nonsing_inv _ (Ne.isUnit d'), map_one]
  have : σ = E.subtype.mapMatrix (A' * B'⁻¹) := by rw [map_mul, eA, ← h, Matrix.mul_assoc, e1, Matrix.mul_one]
  rw [this]; exact ((A' * B'⁻¹) i j).2
theorem w940122 {M n ω : ℕ} {𝒥 : w007973 g r M} (K : Subfield ℂ) (ε : Bool) (i j : Fin (g + r)) :
    w682469 K fun x : w524132 𝒥 n ω → ℂ => v957874 x ε i j := (w682469.v910903 _).add (w682469.v078602 _ fun _ => (w682469.v910903 _).mul (w682469.v910903 _))
theorem w672535 {G : ℕ} {α : v460876 G ℚ} {𝔩 w431854 𝔨 w395336 : Lie G} (h : w773707 α 𝔩 w431854) (h' : w773707 α 𝔨 w395336) : w773707 α (𝔩 ⊓ 𝔨) (w431854 ⊓ w395336) :=
  fun A => and_congr (h A) (h' A)

theorem w175443 (k : w582045) {M n ω : ℕ} {𝒥 : w007973 g r M} {x : w524132 𝒥 n ω → ℂ}
    (tan : ∀ P, Over 𝒥.k₀ P → eval (fun k => x (inl k)) P = 0 → ∀ j,
      ∑ k, eval (fun k => x (inl k)) (pderiv k P) * Sum.elim (fun k => x (inr (inl (j, k)))) (fun _ => 0) k = 0)
    (inv : ∀ j j', ∑ k, x (inr (inr (inr (j, k)))) * x (inr (inl (j', inr (inl k)))) = if j = j' then 1 else 0) :
    ∃ (w927134 : Fin n → Derivation ℚ ℂ ℂ) (C : Subfield ℂ), (∀ t, t ∈ C ↔ ∀ j, w927134 j t = 0) ∧ IsAlgClosed C ∧ 𝒥.k₀ ≤ C ∧
      (∀ j i, w927134 j (x (inl (inl i))) = x (inr (inl (j, i)))) ∧ (∀ e, x (inl (inr e)) ∈ C) ∧
      LinearIndependent ℂ (fun j i => w927134 j (x (inl (inl (inr (inl i)))))) ∧
      n ≤ w836985 C (fun i => x (inl (inl (inr (inl i))))) ∧
      ∀ (y : ℂ) (Q : MvPolynomial (Option (w247873 g r M)) ℂ), Over F.w340002 Q →
        eval (fun o => o.elim y fun i => x (inl (inl (inr (inl i))))) Q = 0 → ∀ j,
        eval (fun o => o.elim y fun i => x (inl (inl (inr (inl i))))) (pderiv none Q) * w927134 j y +
          ∑ i, eval (fun o => o.elim y fun i => x (inl (inl (inr (inl i))))) (pderiv (some i) Q) *
            x (inr (inl (j, inr (inl i)))) = 0 := by
  choose w927134 d1 d2 using fun j => k.w763219.1 _ 𝒥.k₀ _ _ fun P o h => tan P o h j
  obtain ⟨C, c1, c2, w915672, w905775⟩ := k.w763219.2 n w927134
  have d3 : ∀ j i, w927134 j (x (inl (inl i))) = x (inr (inl (j, i))) := fun j i => d2 j (inl i)
  have li : LinearIndependent ℂ (fun j i => w927134 j (x (inl (inl (inr (inl i)))))) :=
    v904143.2 ⟨fun j i => x (inr (inr (inr (j, i)))), fun j j' => by simp only [d3]; exact inv j j'⟩
  refine ⟨w927134, C, c1, c2, fun t ht => (c1 t).2 fun j => d1 j t ht, d3, fun e => (c1 _).2 fun j => d2 j (inr e), li,
    w905775 _ _ li, fun y Q o h j => ?_⟩
  have := w915672 _ Q (fun o => o.elim y fun i => x (inl (inl (inr (inl i))))) (o.mono (w374978 C)) j
  rw [h, map_zero, Fintype.sum_option] at this
  simp only [Option.elim_none, Option.elim_some, d3] at this
  exact this.symm

set_option maxHeartbeats 800000 in
theorem w123244 (G : w486896) (l : w326116) (k : w582045) (b : w920562) (w328250 : w152808) (w916033 : w780877) (w656176 : w694770) : w166946 := by
  intro g
  refine w143928.mono (w143928.v873474 (b.w043067 g) (w143928.v873474 (b.w817102 g) (w143928.v873474 (b.w091004 g) (w328250 g)))) ?_
  rintro M hM ⟨⟨c, 𝒯, hg⟩, al, pr, as⟩ r 𝔲 D 𝔮 𝒰 p z hu z0 hp
  obtain ⟨𝒮, w450950, w550545, w433438⟩ := as r
  obtain ⟨S, S1, w649985, w831177⟩ := w063935 𝔲
  have hs : D.Spec := (al r 𝔲 D).1
  have w841755 := b.w860498 g r M c 𝒯 hg
  have w914363 := b.w946606 g r M c 𝒯 hg
  obtain ⟨⟨w942810, hm⟩, hd⟩ := b.w409611 g r M c 𝒯 hg
  have pl := fun p : ℕ → w300491 (g + r) => w916033 g r M c 𝒯 hg F.w340002 𝒰 p inferInstance le_rfl
  have w776018 : ∀ 𝔲 (D : v974137 g r M 𝔲), ∀ T ∈ w982834 g r, D.w627172 T = v857391 F.w340002 (D.θ T) := fun 𝔲 D T hT =>
    (((w914363 𝔲 D).2.1 F.w340002).2.2 T hT).2.2.1 inferInstance
  have pc : ∀ γ ∈ w457624 g r M, ∀ T ∈ w982834 g r, w478944 (co M T) (co M (v089970 γ.1 T)) := fun γ h => ((w841755.mem γ).1 h).2
  obtain ⟨𝒥, w117811, ev⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun 𝒥 m => ∃ ω ∈ Set.Iic (w457948 𝔮 (p 0)),
      ∃ T x, Germ D 𝔮 (p m) 𝒥.k₀ 𝒥 z ω S T x) w450950).1 (Eventually.of_forall fun m => by
    have := w656176 hg hs hu w433438 S1 w831177 (hp m).1
    rwa [(hp m).2, (hp 0).1.w796677 l (hp m).1] at this)
  obtain ⟨ω, -, ev⟩ := (Ultrafilter.eventually_exists_mem_iff (Set.finite_Iic _)).1 ev
  obtain ⟨X, hT, w648733⟩ := w661483 (α := w300491 (g + r) × (w524132 𝒥 (z + Module.finrank ℚ 𝔲) ω → ℂ)) (P := fun y => y.1 ∈ w982834 g r)
    (Q := fun m y => Germ D 𝔮 (p m) 𝒥.k₀ 𝒥 z ω S y.1 y.2) (ev.mono fun m ⟨T, x, h⟩ => ⟨(T, x), h.adm.1, h⟩)
  obtain ⟨T, x, rfl⟩ : ∃ (T : ℕ → _) (x : ℕ → _), X = fun m => (T m, x m) := ⟨fun m => (X m).1, fun m => (X m).2, rfl⟩
  simp only at hT w648733
  clear ev
  have w634411 := 𝒥.w361913.2
  have w139685 : ∀ᶠ m in (𝒰 : Filter ℕ), (fun i => x m (inl (inl (inr (inl i))))) = F.v343061 (co M) 𝒥.c₀ (T m) :=
    w648733.mono fun m h => funext fun i => h.val _
  have lc : ∀ᶠ m in (𝒰 : Filter ℕ), D.v807956 F.w340002 (T m) = D.v807956 F.w340002 (p m) ∧
      v857391 F.w340002 (co M (T m)) ≤ z + Module.finrank ℚ 𝔲 := (w648733.and w139685).mono fun m ⟨h, e⟩ => by
    obtain ⟨-, C, -, c2, -, -, -, -, w548892, -⟩ := w175443 k h.tan h.inv
    have n0 := (𝒥.op _ h.mem).2.1
    rw [e] at w548892
    have r1 := w548892.trans (w947510 k.hRK C n0)
    have r2 := ((k.hRK _ _ F.w340002 _ _ (hm.ne _ (hT m)) (hm.ne _ (hT m))).2.2.2 C (w374978 C)).1
    have w080042 := (((w914363 𝔲 D).2.1 F.w340002).2.2 _ (hT m)).2.1
    have sub : D.v807956 F.w340002 (T m) ⊆ D.v807956 F.w340002 (p m) := w540491 (w434812 _ _ _ _) h.loc
    have w773159 : D.w627172 (T m) ≤ D.w627172 (p m) := D.w522308 G sub
    have w126696 := w776018 _ D _ (hT m)
    have w884570 := (hp m).2
    refine ⟨?_, by omega⟩
    by_contra w713276
    have w260135 := (G.f.w508321 _ _ _ D.θ D.𝒯 D.model).2 (w914363 𝔲 D).1 F.w340002 inferInstance
    have : D.w627172 (T m) < D.w627172 (p m) := ((G.f.w398042 _ _ _ (D.w318652 G)).2.2.2.2 _ (w260135 _ (hT m)).1).2 _ (w260135 _ (hp m).1.1).1
      (sub.ssubset_of_ne w713276)
    omega
  obtain ⟨⟨ξ, hξ⟩, w831555⟩ := k.w377134 _ 𝒥.k₀ 𝒰 x 𝒥.w361913.1
  obtain ⟨w927134, C, c1, c2, w915672, w905775, w383179, w550517, -, w421463⟩ := w175443 k (x := ξ) (fun P o h j =>
    ((w682469.v078602 _ fun i => (w682469.ev (o.v282541 i) fun _ => w682469.v910903 _).mul
      (f' := fun x => Sum.elim (fun k => x (inr (inl (j, k)))) (fun _ => 0) i)
      (by cases i; exacts [w682469.v910903 _, w682469.const (zero_mem _)])).v054060 hξ).2
      ((w648733.and (((w682469.ev o fun _ => w682469.v910903 _).v054060 hξ).1 h)).mono fun m y => y.1.tan P o y.2 j))
    fun j j' => (((w682469.v078602 _ fun _ => (w682469.v910903 _).mul (w682469.v910903 _)).eq (w682469.const (by
      split_ifs; exacts [one_mem _, zero_mem _])) hξ).2 (w648733.mono fun m y => y.inv j j'))
  obtain ⟨T₁, m1, e1, 𝔫, n1, w570428, w074350, ⟨T₀, w579066, t0⟩, w888237⟩ := w550545 𝒥 w117811 _ (fun i => ξ (inl (inl i))) w927134 C c1 w915672 (by omega)
    (fun P o hP j => by
      simp only [w905775]
      refine ((w682469.ev o (e := fun x => Sum.elim (fun i => x (inl (inl i))) fun i => x (inr (inl (j, i))))
        fun i => by cases i <;> exact w682469.v910903 _).v054060 hξ).2 (w648733.mono fun m y => ?_)
      obtain ⟨Δ, w223984, y2⟩ := y.w518041 j
      simp only [y.val, y2]
      exact hP _ y.mem Δ w223984) w550517
  obtain ⟨w802905, w538570, -⟩ := 𝒥.op _ m1
  have w667955 : w978083 F.w340002 𝒰 (fun m => F.v343061 (co M) 𝒥.c₀ (T m)) (F.v343061 (co M) 𝒥.c₀ T₁) := fun P o => by
    rw [e1, hξ.comp (fun i => inl (inl (inr (inl i)))) P (o.mono w634411)]
    exact eventually_congr (w139685.mono fun m e => by simp only [e])
  have L1 := ((pl T hT).2 𝔲 D).1 T₁ w802905 _ w538570 w667955
  have cS := v974137.w880715 G hs (⟨𝔮, p 0, (hp 0).1, hu, rfl⟩ : D.w060384 _)
  obtain ⟨γ, hγ, 𝔟, w391106, le, w564880⟩ := w888237 𝔮 (p 0) (hp 0).1 (w540491 (w467120 (w374978 C)
    ((((w914363 𝔲 D).2.1 F.w340002).2.1 _).1 cS).1) (L1.v509008 cS (w648733.mono fun m y => w884074 _ ((hp 0).1.w784722.2 y.adm))))
  have w514469 := w822929 l hγ
  obtain ⟨-, t1, t2⟩ := w120770 G l w514469 w391106
  obtain ⟨w823203, -, w748634, w874698⟩ := t2 T₁ w802905
  choose Δ w528165 w637033 using w570428
  obtain ⟨Λ, l1, w079641⟩ := w108093 b.hB1 w841755 w802905 w538570
  have hp' : (Real.pi * I : ℂ) ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
  have w316179 : v482476 g 𝔲 ≤ 𝔫 := fun A hA => by
    obtain ⟨Y, hY, rfl⟩ := ((l.w057649 g r).2.2.1 𝔲 A).1 hA
    obtain ⟨a, w986238⟩ := w649985 Y hY
    refine (l.w077218 g r 𝔫 T₁ n1).2.2.2.2 Y ?_
    rw [w986238]
    change w906326 g r _ ∈ _
    rw [map_sum]
    refine sum_mem fun i _ => ?_
    have w419095 : (v394629 g ((Real.pi * I : ℂ)⁻¹ • v708981 (w343542 (S i)))).IsSymm := by
      simpa using (w949853 l w802905 (S := (Real.pi * I : ℂ)⁻¹ • v708981 (w343542 (S i)))
        ((((D.symm _ (S1 i)).map _).map _).smul _)).1.1.sub w802905.1
    have := w079641 _ ((w722007 l n1 (w528165 (Fin.natAdd z i))).sub w419095) (by
      rw [map_sub, ← l1, ← l1, w637033, sub_eq_zero]
      ext j
      rw [w718736 l b.hB1 w802905 _ (D.symm _ (S1 i)), e1, w905775]
      exact ((w682469.v910903 _).eq ((w682469.const (SubfieldClass.ratCast_mem _ _)).mul (w682469.v910903 _)) hξ).2 (w648733.mono fun m y => y.w255345 i j))
    have e : w906326 g r (a i • v708981 (w343542 (S i))) = (a i * (Real.pi * I)) • Δ (Fin.natAdd z i) := by
      rw [sub_eq_zero.1 this]
      change _ = _ • w906326 g r _
      rw [← map_smul, smul_smul, mul_inv_cancel_right₀ hp']
    rw [e]; exact Submodule.smul_mem _ _ (w528165 _)
  have w641148 : z + Module.finrank ℚ 𝔲 ≤ w457948 𝔫 T₁ := by
    have : LinearIndependent ℂ fun j => (⟨Δ j, w528165 j⟩ : w481299 𝔫 T₁) :=
      LinearIndependent.of_comp (Λ ∘ₗ (w481299 𝔫 T₁).subtype) (by
        convert w550517 using 1
        exact funext fun j => (l1 _).symm.trans (w637033 j))
    have := this.fintype_card_le_finrank
    rwa [Fintype.card_fin] at this
  have w075445 : w836985 C (fun e : v297605 (g + r) => ξ (inl (inl (inl e)))) ≤ ω :=
    w857778 k.hRK (t := fun s => ξ (inr (inr (inl s)))) fun E hE ht e => by
      have lm : ∀ ε i j, v957874 ξ ε i j ∈ E := fun ε i j =>
        add_mem (hE (w383179 _)) (sum_mem fun s _ => mul_mem (ht s) (hE (w383179 _)))
      refine w409762 (σ := Matrix.of fun i j => ξ (inl (inl (inl (i, j))))) ?_
        (((w682469.det (w940122 _ true)).v164908 hξ).2 (w648733.mono fun m y => y.det)) (lm false) (lm true) e.1 e.2
      ext i j
      refine ((w682469.v078602 Finset.univ fun a => (w682469.v910903 (inl (inl (inl (i, a))))).mul (w940122 _ true a j)).eq
        (w940122 _ false i j) hξ).2 (w648733.mono fun m y => ?_)
      simp only [y.val]
      exact congrFun (congrFun y.rel i) j
  have w837989 := pc γ hγ T₁ w802905
  have w247127 : v089970 γ.1 T₀ ∈ v460018 𝔟 (v089970 γ.1 T₁) := w748634 ▸ Set.mem_image_of_mem _ w579066
  have w368369 : ∀ c i, co M (v089970 γ.1 T₀) i / co M (v089970 γ.1 T₀) c ∈ C := fun c i => by
    rw [w163302 (pc γ hγ T₀ w579066.1)]; exact t0 c i
  have L2 := L1.v477196 w564880.1 (D.w626171 G l hγ w802905)
  have nb := w823203 n1
  generalize v089970 γ.1 T₀ = T₂ at w247127 w368369
  generalize v089970 γ.1 T₁ = q at w564880 w874698 w837989 w247127 L2 nb
  have ub := t1 𝔲 w316179
  have w407604 := w564880.w682124 l nb
  refine ⟨𝔟, q, ub, le, w407604, L2.congr (lc.mono fun m y => ⟨by rw [y.1]; exact w930791 _ _ (hp m).1.1,
    by rw [← y.1]; exact w930791 _ _ (hT m)⟩), by omega, fun w271382 w200115 D₁ s => ?_⟩
  obtain ⟨q', w619114, w929072, alg⟩ : ∃ q' ∈ v460018 𝔟 q, w668408 w271382 q' ∧ w854883 ⊥ (D₁.θ q') (co M q') := by
    obtain ⟨q₀, x1, w838305, -⟩ := s.ex q w407604
    obtain ⟨⟨𝒵, -, w617143⟩, w020316⟩ := b.w404797 g r M c 𝒯 hg w200115 D₁
    obtain ⟨Z, -, w512847⟩ := w617143 q₀ w838305.1
    obtain ⟨s1, -, -, Sf, -, w407511⟩ := w020316 Z q₀ w512847
    obtain ⟨w215507, w550863⟩ := w407511.self_of_nhdsWithin w838305.1
    have y : q₀ + v394629 g (Matrix.of (Sf q₀)) ∈ v460018 (v482476 g w200115) q₀ := by
      rw [(((l.w556812 g r).2.2 _ w838305.1).2.2.2.2.2 w200115 D₁.symm).2.2.2]; exact ⟨_, w215507, rfl⟩
    exact ⟨_, ((l.w077218 g r 𝔟 q nb).2.1 q₀ x1).2.1 ▸ w208748 (s.le.2.2.2.trans inf_le_right) _ y,
      w838305.w784722.1 (w208748 (s.le.2.2.2.trans inf_le_left) _ y), (w020316 Z _ (s1 y)).2.2.1 w550863⟩
  have chain : ∀ E : Subfield ℂ, IsAlgClosed E → ∀ a ∈ v460018 𝔟 q, ∀ c, co M a c ≠ 0 → (∀ i, co M a i / co M a c ∈ E) →
      (∀ i i', D₁.θ q' i' / D₁.θ q' i ∈ E) ∧ ∀ c i, co M q' i / co M q' c ∈ E := fun E hE a ha c h0 h => by
    have x1 := (pr r _ _ w271382 w200115 a q' s (w407604.w784722.1 (w208748 s.le.1 _ ha))
      (((l.w077218 g r 𝔟 q nb).2.1 a ha).2.1.symm ▸ w619114) w929072).1 𝔲 D D₁ ub
    have w838305 : ∀ i i', D₁.θ q' i' / D₁.θ q' i ∈ E := fun i i' =>
      w996827 (w532189 (w441961 (w374978 E) (w574919 D h0 h)) (x1 i i'))
    exact ⟨w838305, fun c i => w996827 (w532189 (w441961 bot_le w838305) (alg c i))⟩
  obtain ⟨c₂, h₂⟩ := Function.ne_iff.1 (hm.ne T₂ w247127.1)
  obtain ⟨w490342, w969806⟩ := chain C c2 T₂ w247127 c₂ h₂ (w368369 c₂)
  have w011199 : w457948 𝔟 q + D₁.w627172 q' + z ≤ ω + D.w627172 q := by
    have r1 := w137242 C w837989
    have r2 := (((w914363 𝔲 D).2.1 C).2.2 q w564880.1).2.1
    have w080042 := ((k.hRK _ _ (w397363 F.w340002 (D₁.θ q')) _ _ (D.v164908 w564880.1) (D.v164908 w564880.1)).2.2.2 C (w441961 (w374978 C) w490342)).1
    obtain ⟨-, w773159, w126696, -⟩ := k.hRK _ _ F.w340002 _ _ (D.v164908 w564880.1) (D₁.v164908 w929072.1)
    have w884570 := w126696.1 ((pr r _ _ w271382 w200115 q q' s w407604 w619114 w929072).1 𝔲 D D₁ ub)
    have w597132 := w776018 _ D _ w564880.1
    have w969214 := w776018 _ D₁ _ w929072.1
    have w841389 : w457948 𝔫 T₁ + (z + Module.finrank ℚ 𝔲) ≤ ω + v857391 C (co M T₁) := w074350.trans (Nat.add_le_add_right w075445 _)
    omega
  obtain ⟨c₁, h₁⟩ := Function.ne_iff.1 (hm.ne q' w929072.1)
  obtain ⟨U, hU, u0⟩ := hm.w344779 q' w929072.1
  have q0 := w854379 w837989 w538570
  have w959722 : ∀ i, co M q i / co M q 𝒥.c₀ = ξ (inl (inl (inr (inl i)))) := fun i =>
    (w163302 w837989 _ _).trans (congrFun e1 i)
  obtain ⟨y, hy⟩ := (w831555 ξ hξ).2 _ (F.v343061 (co M) c₁ q') fun i => mem_algebraicClosure_iff.1
    ((chain (algebraicClosure ↥(𝒥.k₀ ⊔ Subfield.closure (Set.range ξ)) ℂ).toSubfield
      (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed q (w529582 _ w564880.1) _ q0 fun i => by
        rw [w959722]
        exact mem_algebraicClosure_iff.2 (w119619 (SetLike.le_def.1 le_sup_right
          (Subfield.subset_closure ⟨_, rfl⟩)))).2 c₁ i)
  have w405995 := ((k.w377134 _ 𝒥.k₀ 𝒰 y 𝒥.w361913.1).2 _ (hy.comp inr)).1
  obtain ⟨a'', w845128, w986238⟩ := w661483 (𝒰 := 𝒰) (P := fun a => a ∈ w982834 g r)
    (Q := fun m a => co M a c₁ ≠ 0 ∧ F.v343061 (co M) c₁ a = y m) (by
      filter_upwards [w405995, ((w682469.v910903 c₁).eq (w682469.const (one_mem _)) (hy.comp inr)).1 (div_self h₁),
        ((w682469.v227210 U fun i => w682469.v910903 i).v164908 (hy.comp inr)).1 (Finset.prod_ne_zero_iff.2 fun i hi =>
          div_ne_zero (Finset.prod_ne_zero_iff.1 u0 i hi) h₁)] with m x1 w838305 w862646
      exact w286968 hm hd w838305 ⟨U, hU, w862646⟩ fun e P w223984 y2 w501625 => x1 P (y2.mono w634411) (by
        change eval (F.v343061 (co M) c₁ q') P = 0
        rw [w949402, w145791 w223984, w501625 _ w929072.1, mul_zero]))
  have w556393 := ((pl a'' w845128).2 w200115 D₁).1 q' w929072.1 c₁ h₁ fun P o =>
    (hy.comp inr P (o.mono w634411)).trans (eventually_congr (w986238.mono fun m e => by simp only [e.2, Sum.elim_inr]))
  obtain ⟨-, 𝒬, w413276, w565278⟩ := pr r _ _ w271382 w200115 q q' s w407604 w619114 w929072
  have rel : ∀ᶠ m in (𝒰 : Filter ℕ), ∀ P ∈ 𝒬, eval (fun e => x m (inl (inl (inr (inl e.1)))) * y m e.2) P = 0 :=
    (eventually_all_finset 𝒬).2 fun P hP => by
      obtain ⟨o, e, he⟩ := w413276 P hP
      refine ((w682469.ev (Over.mono o w634411) (e := fun v e => v (inl (inl (inl (inr (inl e.1))))) * v (inr e.2))
        fun _ => (w682469.v910903 _).mul (w682469.v910903 _)).v054060 hy).1 ?_
      simp only [Sum.elim_inl, Sum.elim_inr, ← w959722, F.v343061]
      rw [w638543 he, (w565278 q w564880.1 q' w929072.1).2 ⟨1, one_mem _, 1, one_mem _, by rwa [v834731], by rwa [v834731],
        by rwa [v834731, v834731]⟩ P hP, mul_zero]
  choose Q w087246 w105579 w358612 using fun i => w514560 k.w763219 (K := F.w340002) (x := fun i => ξ (inl (inl (inr (inl i)))))
    (y := F.v343061 (co M) c₁ q' i) fun E hE _ hx => (chain E hE q (w529582 _ w564880.1) _ q0 fun i => (w959722 i).symm ▸ hx i).2 c₁ i
  have w855738 : ∀ i {P : MvPolynomial (Option (w247873 g r M)) ℂ}, Over F.w340002 P → w682469 𝒥.k₀
      fun v : w524132 𝒥 (z + Module.finrank ℚ 𝔲) ω ⊕ w247873 g r M → ℂ =>
        eval (fun o => o.elim (v (inr i)) fun j => v (inl (inl (inl (inr (inl j)))))) P := fun i P o =>
    w682469.ev (o.mono w634411) fun o => by cases o <;> exact w682469.v910903 _
  have w659559 : ∀ᶠ m in (𝒰 : Filter ℕ), ∀ i, y m i ∈ F.w340002 := by
    filter_upwards [w648733, w139685, lc, w986238, eventually_all.2 fun i => ((w855738 i (w087246 i)).v054060 hy).1 (w105579 i),
      eventually_all.2 fun i => ((w855738 i ((w087246 i).v282541 none)).v164908 hy).1 (w358612 i),
      eventually_all.2 fun i => eventually_all.2 fun j => ((w682469.v078602 Finset.univ fun a => (w855738 i ((w087246 i).v282541 (some a))).mul
        (w682469.v910903 (inl (inr (inl (j, inr (inl a))))))).v054060 hy).1 (by
          have := w421463 _ _ (w087246 i) (w105579 i) j
          rwa [show w927134 j (F.v343061 (co M) c₁ q' i) = 0 from (c1 _).1 (w969806 c₁ i) j, mul_zero, zero_add] at this)]
      with m h e x0 x1 w838305 w862646 w023185
    obtain ⟨w806956, w145145, d1, d2, -, -, -, -, w933416, w624631⟩ := w175443 k h.tan h.inv
    have n0 := (𝒥.op _ h.mem).2.1
    have w223984 : y m c₁ = 1 := by rw [← x1.2]; exact div_self x1.1
    have w253539 : y m ≠ 0 := fun e => one_ne_zero (w223984.symm.trans (congrFun e c₁))
    have w436532 : ∀ i, y m i ∈ w145145 := fun i => (d1 _).2 fun j => by
      have := w624631 (y m i) _ (w087246 i) (w838305 i) j
      have w822701 := w023185 i j
      simp only [Sum.elim_inl, Sum.elim_inr] at w822701
      rw [w822701, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_left (w862646 i)
    have w680947 : ∀ i, IsAlgebraic (w397363 F.w340002 (co M (T m))) (y m i) := fun i =>
      w756933 k.w763219 (x := fun i => x m (inl (inl (inr (inl i))))) (fun j => by
        rw [congrFun e j]; exact w589352 _ _ _ _) ((w087246 i).mono le_sup_left) (w838305 i) (w862646 i)
    obtain ⟨-, w773159, w126696, -⟩ := k.hRK _ _ F.w340002 _ _ (hm.ne _ (hT m)) w253539
    have w884570 := w126696.1 fun c i => by rw [div_eq_mul_inv]; exact (w680947 i).mul (w680947 c).inv
    rw [e] at w933416
    have r1 := w933416.trans (w947510 k.hRK w145145 n0)
    have r2 := ((k.hRK _ _ (w397363 F.w340002 (y m)) _ _ (hm.ne _ (hT m)) (hm.ne _ (hT m))).2.2.2 w145145
      (w441961 (w374978 w145145) fun c i => div_mem (w436532 i) (w436532 c))).1
    have w080042 := x0.2
    intro i
    simpa [w223984] using (w918285 (K := F.w340002) k.hRK w253539).1 (by omega) c₁ i
  have w770535 : ∀ T', w668408 w271382 T' → w496948 𝔟 T' := fun T' h =>
    (((l.w556812 g r).2.2 T' h.1).2.2.2.1 𝔟 nb.2.1).2 ((h.w731507 l).trans (s.le.2.2.1.trans s.le.2.1))
  obtain ⟨A, -, hA⟩ := w661483 (𝒰 := 𝒰) (α := w300491 (g + r) × w300491 (g + r)) (P := fun _ => True)
    (Q := fun m A => D₁.v807956 F.w340002 A.2 = D₁.v807956 F.w340002 (a'' m) ∧ D.v807956 F.w340002 A.1 = D.v807956 F.w340002 (p m) ∧ A.2 ∈ v460018 𝔟 A.1 ∧
      w496948 𝔟 A.1 ∧ w668408 w271382 A.2 ∧ D₁.w627172 A.2 = 0 ∧ w457948 𝔟 q + D₁.w627172 q' + z ≤ w457948 (𝔟 ⊓ w240665 𝔲 A.1) A.1 + D.w627172 q) (by
      filter_upwards [w648733, w139685, lc, w986238, rel, w659559] with m h e x0 x1 w838305 w862646
      obtain ⟨_, ⟨⟨δ, δ'⟩, ⟨w223984, y2, w501625⟩, rfl⟩, ⟨a, w822701, w372155⟩, w556408⟩ := h.min
        ((fun d : w467740 (g + r) × w467740 (g + r) => v089970 d.1.1 '' v460018 𝔟 (v089970 d.2.1 (a'' m))) ''
          {d | d.1 ∈ w457624 g r M ∧ d.2 ∈ w457624 g r M ∧ w668408 w271382 (v089970 d.2.1 (a'' m))}) ((Set.to_countable _).image _) (by
          rintro _ ⟨d, ⟨w223984, -, w501625⟩, rfl⟩
          obtain ⟨𝔩, w284511⟩ := w648601 G d.1 𝔟
          obtain ⟨w617143, -, w020316, -⟩ := (w120770 G l (w822929 l w223984) w284511).2.2 _ w501625.1
          exact ⟨𝔩, _, w617143 (w770535 _ w501625), w020316⟩) fun T' hT' n' hf => by
          obtain ⟨δ, w223984, δ', y2, w617143, w020316, w209388⟩ := (w565278 T' hT' _ (w845128 m)).1 fun P hP => by
            obtain ⟨o, d, hd⟩ := w413276 P hP
            have := hf _ (w682469.ev (Over.mono o w634411) (e := fun v e => v e.1 * y m e.2)
              fun e => (w682469.v910903 _).mul (w682469.const (w634411 (w862646 _)))) (by rw [← e]; exact w838305 P hP)
            rw [← x1.2] at this
            exact (mul_eq_zero.1 ((w638543 hd _ _ _ _).symm.trans this)).resolve_left
              (pow_ne_zero _ (inv_ne_zero (mul_ne_zero n' x1.1)))
          refine ⟨_, ⟨(δ⁻¹, δ'), ⟨inv_mem w223984, y2, w020316⟩, rfl⟩, v089970 δ.1 T', ⟨w617143.1, ?_⟩, w303234 G l (w822929 l w223984) hT'⟩
          simpa using neg_mem w209388.2
      simp only at w223984 y2 w501625 w822701 w372155 w556408
      obtain ⟨w617143, w020316, -⟩ := (l.w077218 g r 𝔟 _ (w770535 _ w501625)).2.1 a w822701
      obtain ⟨𝔩, w284511⟩ := w648601 G δ 𝔟
      obtain ⟨w209388, -, w574720, -⟩ := (w120770 G l (w822929 l w223984) w284511).2.2 _ w822701.1
      have w251368 := ((w120770 G l (w822929 l w223984) (w672535 w284511 (w905032 G l (w822929 l w223984) 𝔲 w822701.1))).2.2 _ w822701.1).2.2.2
      rw [w372155] at w209388 w574720 w251368
      have w640571 := w556408 𝔩 (w209388 w617143) (by rw [← w020316, w574720])
      have w763863 : D₁.v807956 F.w340002 (v089970 δ'.1 (a'' m)) = D₁.v807956 F.w340002 (a'' m) := w706215 _ (D₁.w626171 G l y2 (w845128 m))
      have w678004 : D.v807956 F.w340002 (T m) = D.v807956 F.w340002 a := by rw [← w372155]; exact w706215 _ (D.w626171 G l w223984 w822701.1)
      have w513169 : D₁.w627172 (a'' m) = 0 := by
        rw [w776018 _ D₁ _ (w845128 m)]
        exact (w918285 k.hRK (D₁.v164908 (w845128 m))).2 (w574919 D₁ x1.1 fun i => by
          have := w862646 i
          rw [← x1.2] at this
          exact this)
      refine ⟨(a, v089970 δ'.1 (a'' m)), trivial, w763863, w678004.symm.trans x0.1, w020316.symm ▸ w529582 _ w501625.1, w617143, w501625, ?_, ?_⟩
      · rw [← w513169]; unfold v974137.w627172; simp only [w763863]
      · simp only; omega)
  exact ⟨fun m => (A m).1, fun m => (A m).2, q', w619114, w929072, w556393.congr (hA.mono fun m y =>
    ⟨by rw [← y.1]; exact w930791 _ _ y.2.2.2.2.1.1, by rw [y.1]; exact w930791 _ _ (w845128 m)⟩), hA.mono fun m y => y.2⟩
end w228282
