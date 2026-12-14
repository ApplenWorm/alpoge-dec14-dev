module

public import P.M34784
public import P.M78387
public import P.M81169
public import P.M62551
public import P.M94857
public import P.M74183

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w167928.w409622

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

variable {w : w883580.w178017}

namespace w584956

theorem w520036 {a b : ℕ} (h : a = b) (x : ZMod b) :
    ((Equiv.cast (congrArg ZMod h)).symm x).val = x.val := by
  subst h; rfl

end w584956

theorem w231816 {sc : w816080} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {P : σ → w189047}
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (J : ∀ α, w.w514595 sc (q α) (w858600 h η P α))
    (ζ' : ∀ α, α ∈ (Finset.univ : Finset σ) → w551197 w sc (q' α) (w858600 h η P α))
    (hζ : ∀ α (hα : α ∈ (Finset.univ : Finset σ)), w648824.w464626 (ζ' α hα))
    (Y : w889322 w (∀ k : σ × Fin N, ZMod (w686745 N Finset.univ q q' k))) {R D o d ε' : ℝ}
    (hY : ∀ Z : w131897 → ∀ k : σ × Fin N, ZMod (w686745 N Finset.univ q q' k), w369767 Z →
      dist (Y.Y Z)
          (((w889322.box (w889322.v361912 fun k : {k : σ × Fin N // k.1 ∈ (Finset.univ : Finset σ)} => (ζ' k.1.1 k.2).tow889322)
            (w889322.v361912 fun k : {k : σ × Fin N // k.1 ∉ (Finset.univ : Finset σ)} => (J k.1.1).tow889322)).v663963
            (w967665 N Finset.univ q q') (w466073 N Finset.univ q q')).Y Z) ≤ d ∧
        w.v090508 (Y.Y Z) R D o)
    (hd : d ≤ ε' * Real.sqrt (Fintype.card (σ × Fin N))) :
    Nonempty (v568754 w sc h η (fun p : σ × Fin N => P p.1) (fun p : σ × Fin N => q' p.1) D R o ε') := by
  have hbq : ∀ k : σ × Fin N, w686745 N Finset.univ q q' k = q' k.1 := fun k => if_pos (Finset.mem_univ _)
  let e : (∀ k : σ × Fin N, ZMod (w686745 N Finset.univ q q' k)) ≃ (∀ k : σ × Fin N, ZMod (q' k.1)) :=
    Equiv.piCongrRight fun k => Equiv.cast (congrArg ZMod (hbq k))
  have hu : ∀ X : w131897 → (∀ k : σ × Fin N, ZMod (q' k.1)), w369767 X → w369767 fun o => e.symm (X o) :=
    fun X hX => w063112.w523873 hX e.symm
  refine ⟨⟨fun p => ζ' p.1 (Finset.mem_univ p.1), fun p => hζ p.1 (Finset.mem_univ p.1), Y.v663963 e.symm hu,
    fun X hX => (hY _ (hu X hX)).2, fun X hX => ?_⟩⟩
  set w048350 : w131897 → ∀ k : σ × Fin N, ZMod (w686745 N Finset.univ q q' k) := fun o => e.symm (X o) with w051239
  have h1 := (hY w048350 (hu X hX)).1
  set Z₂ := fun o => (w967665 N Finset.univ q q' (w048350 o)).1 with w369588
  set Z₃ := fun o => (w967665 N Finset.univ q q' (w048350 o)).2 with w916030
  have w512847 : w369767 (v908891 Z₂ Z₃) := w466073 N Finset.univ q q' w048350 (hu X hX)
  obtain ⟨w938864, -, -⟩ := w250976.1 w512847
  have w764905 : ∀ o (k : {k : σ × Fin N // k.1 ∈ (Finset.univ : Finset σ)}), Z₂ o k = X o k.1 := by
    intro o k
    show (((e.symm (X o)) k.1).val : ZMod (q' k.1.1)) = X o k.1
    rw [show ((e.symm (X o)) k.1).val = (X o k.1).val from
      w584956.w520036 (hbq k.1) (X o k.1), ZMod.natCast_zmod_val]
  have hempty : IsEmpty {k : σ × Fin N // k.1 ∉ (Finset.univ : Finset σ)} :=
    ⟨fun k => k.2 (Finset.mem_univ _)⟩
  have h0 : (w889322.v361912 fun k : {k : σ × Fin N // k.1 ∉ (Finset.univ : Finset σ)} => (J k.1.1).tow889322).Y Z₃ = 0 := by
    change w381257 Finset.univ _ = 0
    exact w357961.w080701.w728385 fun i _ => (IsEmpty.false i).elim
  obtain ⟨w721131, hindep⟩ := w834876.1 w938864
  obtain ⟨𝒦, w209780, hmem, -⟩ := w525773 hindep (x := fun k => (ζ' k.1.1 k.2).tow889322.Y fun o => Z₂ o k)
    fun k => ⟨w755866 w.A.prod ((ζ' k.1.1 k.2).tow889322.mean _ (w721131 k)), (ζ' k.1.1 k.2).tow889322.fix _ (w721131 k)⟩
  have hpi : (w889322.v361912 fun k : {k : σ × Fin N // k.1 ∈ (Finset.univ : Finset σ)} => (ζ' k.1.1 k.2).tow889322).Y Z₂ =
      (w889322.v361912 fun p : σ × Fin N => (ζ' p.1 (Finset.mem_univ p.1)).tow889322).Y X := by
    change w381257 Finset.univ _ = w381257 Finset.univ _
    rw [← Finset.map_univ_equiv (Equiv.subtypeUnivEquiv (fun k : σ × Fin N => Finset.mem_univ k.1)).symm,
      w368836.w200271 w209780 _ fun k _ => hmem _]
    refine w660159 fun k _ => ?_
    simp only [w764905]
    rfl
  have w036682 : ((w889322.box (w889322.v361912 fun k : {k : σ × Fin N // k.1 ∈ (Finset.univ : Finset σ)} => (ζ' k.1.1 k.2).tow889322)
      (w889322.v361912 fun k : {k : σ × Fin N // k.1 ∉ (Finset.univ : Finset σ)} => (J k.1.1).tow889322)).v663963
      (w967665 N Finset.univ q q') (w466073 N Finset.univ q q')).Y w048350 =
      (w889322.v361912 fun p : σ × Fin N => (ζ' p.1 (Finset.mem_univ p.1)).tow889322).Y X := by
    change (w889322.v361912 _).Y Z₂ ⊞₂ (w889322.v361912 _).Y Z₃ = _
    rw [h0, w360789, hpi]
  rw [w036682] at h1
  exact le_trans h1 hd

end w920300.v468098.w167928.w409622
