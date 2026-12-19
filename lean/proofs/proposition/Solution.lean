import Target

noncomputable def omega4 : ℂ := (-1 + Complex.I * Real.sqrt 3) / 2

lemma omega4_sq : omega4 ^ 2 = (-1 - Complex.I * Real.sqrt 3) / 2 := by
  unfold omega4
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  ring_nf
  rw [Complex.I_sq, h3]
  ring

lemma omega4_cube : omega4 ^ 3 = 1 := by
  have h2 := omega4_sq
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  calc omega4 ^ 3 = omega4 ^ 2 * omega4 := by ring
    _ = ((-1 - Complex.I * Real.sqrt 3) / 2) * ((-1 + Complex.I * Real.sqrt 3) / 2) := by
          rw [h2]; rfl
    _ = (1 - Complex.I ^ 2 * (Real.sqrt 3 : ℂ) ^ 2) / 4 := by ring
    _ = 1 := by rw [Complex.I_sq, h3]; ring

lemma omega4_norm : ‖omega4‖ = 1 := by
  have hsq : ‖omega4‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : omega4.re = -1 / 2 := by
      unfold omega4
      simp [Complex.add_re, Complex.mul_re, Complex.div_ofNat_re]
    have him : omega4.im = Real.sqrt 3 / 2 := by
      unfold omega4
      simp [Complex.add_im, Complex.mul_im, Complex.div_ofNat_im]
    rw [hre, him]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hnn : 0 ≤ ‖omega4‖ := norm_nonneg _
  nlinarith

lemma omega4_ne_sq : omega4 ^ 2 ≠ omega4 := by
  intro h
  rw [omega4_sq] at h
  have him := congr_arg Complex.im h
  have h1 : ((-1 - Complex.I * Real.sqrt 3) / 2 : ℂ).im = -Real.sqrt 3 / 2 := by
    simp [Complex.sub_im, Complex.mul_im, Complex.div_ofNat_im]
  have h2 : omega4.im = Real.sqrt 3 / 2 := by
    unfold omega4
    simp [Complex.add_im, Complex.mul_im, Complex.div_ofNat_im]
  rw [h1, h2] at him
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

lemma omega4_ne_zero : omega4 ≠ 0 := by
  intro h
  have := omega4_norm
  rw [h, norm_zero] at this
  norm_num at this

noncomputable def chiVal4 (k : ZMod 3) : ℂ := omega4 ^ k.val

lemma chiVal4_zero : chiVal4 0 = 1 := by
  simp [chiVal4]

lemma chiVal4_one : chiVal4 1 = omega4 := by
  have h1 : (1 : ZMod 3).val = 1 := by decide
  simp [chiVal4, h1]

lemma chiVal4_two : chiVal4 2 = omega4 ^ 2 := by
  have h2 : (2 : ZMod 3).val = 2 := by decide
  simp [chiVal4, h2]

lemma chiVal4_add (a b : ZMod 3) : chiVal4 (a + b) = chiVal4 a * chiVal4 b := by
  have hcube := omega4_cube
  fin_cases a <;> fin_cases b
  · change omega4 ^ ((0 + 0 : ZMod 3).val) = omega4 ^ (0 : ZMod 3).val * omega4 ^ (0 : ZMod 3).val
    simp
  · change omega4 ^ ((0 + 1 : ZMod 3).val) = omega4 ^ (0 : ZMod 3).val * omega4 ^ (1 : ZMod 3).val
    simp
  · change omega4 ^ ((0 + 2 : ZMod 3).val) = omega4 ^ (0 : ZMod 3).val * omega4 ^ (2 : ZMod 3).val
    simp
  · change omega4 ^ ((1 + 0 : ZMod 3).val) = omega4 ^ (1 : ZMod 3).val * omega4 ^ (0 : ZMod 3).val
    simp
  · change omega4 ^ ((1 + 1 : ZMod 3).val) = omega4 ^ (1 : ZMod 3).val * omega4 ^ (1 : ZMod 3).val
    have h11 : (1 + 1 : ZMod 3).val = 2 := by decide
    have h1 : (1 : ZMod 3).val = 1 := by decide
    rw [h11, h1]; ring
  · change omega4 ^ ((1 + 2 : ZMod 3).val) = omega4 ^ (1 : ZMod 3).val * omega4 ^ (2 : ZMod 3).val
    have h12 : (1 + 2 : ZMod 3).val = 0 := by decide
    have h1 : (1 : ZMod 3).val = 1 := by decide
    have h2 : (2 : ZMod 3).val = 2 := by decide
    rw [h12, h1, h2]; ring_nf; exact hcube.symm
  · change omega4 ^ ((2 + 0 : ZMod 3).val) = omega4 ^ (2 : ZMod 3).val * omega4 ^ (0 : ZMod 3).val
    simp
  · change omega4 ^ ((2 + 1 : ZMod 3).val) = omega4 ^ (2 : ZMod 3).val * omega4 ^ (1 : ZMod 3).val
    have h21 : (2 + 1 : ZMod 3).val = 0 := by decide
    have h1 : (1 : ZMod 3).val = 1 := by decide
    have h2 : (2 : ZMod 3).val = 2 := by decide
    rw [h21, h1, h2]; ring_nf; exact hcube.symm
  · change omega4 ^ ((2 + 2 : ZMod 3).val) = omega4 ^ (2 : ZMod 3).val * omega4 ^ (2 : ZMod 3).val
    have h22 : (2 + 2 : ZMod 3).val = 1 := by decide
    have h2 : (2 : ZMod 3).val = 2 := by decide
    rw [h22, h2]
    calc omega4 ^ 1 = omega4 * 1 := by ring
      _ = omega4 * omega4 ^ 3 := by rw [hcube]
      _ = omega4 ^ 2 * omega4 ^ 2 := by ring

lemma chiVal4_norm (k : ZMod 3) : ‖chiVal4 k‖ = 1 := by
  simp [chiVal4, omega4_norm]

lemma chiVal4_mul_star (k : ZMod 3) : chiVal4 k * star (chiVal4 k) = 1 := by
  change chiVal4 k * starRingEnd ℂ (chiVal4 k) = 1
  rw [RCLike.mul_conj]
  have h := chiVal4_norm k
  rw [h]
  norm_num

lemma star_chiVal4_mul (k : ZMod 3) : star (chiVal4 k) * chiVal4 k = 1 := by
  rw [mul_comm, chiVal4_mul_star]

lemma chiVal4_ne_zero (k : ZMod 3) : chiVal4 k ≠ 0 := by
  intro h
  have := chiVal4_norm k
  rw [h, norm_zero] at this
  norm_num at this

abbrev G4 := ↥(alternatingGroup (Fin 5))

def rPerm4 : Fin 5 → Equiv.Perm (Fin 5)
  | 0 => 1
  | 1 => Equiv.swap 0 1 * Equiv.swap 2 3
  | 2 => Equiv.swap 0 2 * Equiv.swap 1 3
  | 3 => Equiv.swap 0 3 * Equiv.swap 1 2
  | 4 => Equiv.swap 0 4 * Equiv.swap 1 2

lemma rPerm4_mem (i : Fin 5) : rPerm4 i ∈ alternatingGroup (Fin 5) := by
  fin_cases i <;>
    simp [rPerm4, Equiv.Perm.mem_alternatingGroup, map_mul]

def r4 (i : Fin 5) : G4 := ⟨rPerm4 i, rPerm4_mem i⟩

lemma r4_apply_zero (i : Fin 5) : (r4 i : Equiv.Perm (Fin 5)) 0 = i := by
  fin_cases i <;> decide

def pairOf4 (a b : Fin 5) : ZMod 3 :=
  if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) then 0
  else if (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨ (a = 1 ∧ b = 4) ∨ (a = 4 ∧ b = 1) then 1
  else 2

def chiPow4 (p : Equiv.Perm (Fin 5)) : ZMod 3 := pairOf4 (p 1) (p 2)

def oddPerm4 (x1 x2 x3 x4 : Fin 5) : Equiv.Perm (Fin 5) :=
  match x1, x2, x3, x4 with
  | 1, 2, 4, 3 => Equiv.swap 3 4
  | 1, 3, 2, 4 => Equiv.swap 2 3
  | 1, 4, 3, 2 => Equiv.swap 2 4
  | 2, 1, 3, 4 => Equiv.swap 1 2
  | 2, 3, 4, 1 => Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4
  | 2, 4, 1, 3 => Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 2 4
  | 3, 1, 4, 2 => Equiv.swap 1 2 * Equiv.swap 1 3 * Equiv.swap 3 4
  | 3, 2, 1, 4 => Equiv.swap 1 3
  | 3, 4, 2, 1 => Equiv.swap 1 2 * Equiv.swap 1 3 * Equiv.swap 2 4
  | 4, 1, 2, 3 => Equiv.swap 1 2 * Equiv.swap 1 3 * Equiv.swap 1 4
  | 4, 2, 3, 1 => Equiv.swap 1 4
  | _, _, _, _ => Equiv.swap 1 2 * Equiv.swap 1 4 * Equiv.swap 2 3

lemma sign_odd_swap1 (a b : Fin 5) (h : a ≠ b) :
    Equiv.swap a b ∉ alternatingGroup (Fin 5) := by
  simp [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap h]

lemma sign_odd_swap3 (a b c d e f : Fin 5) (h1 : a ≠ b) (h2 : c ≠ d) (h3 : e ≠ f) :
    Equiv.swap a b * Equiv.swap c d * Equiv.swap e f ∉ alternatingGroup (Fin 5) := by
  simp [Equiv.Perm.mem_alternatingGroup, map_mul,
    Equiv.Perm.sign_swap h1, Equiv.Perm.sign_swap h2, Equiv.Perm.sign_swap h3]

lemma oddPerm4_not_mem (x1 x2 x3 x4 : Fin 5) :
    oddPerm4 x1 x2 x3 x4 ∉ alternatingGroup (Fin 5) := by
  unfold oddPerm4
  split
  · exact sign_odd_swap1 3 4 (by decide)
  · exact sign_odd_swap1 2 3 (by decide)
  · exact sign_odd_swap1 2 4 (by decide)
  · exact sign_odd_swap1 1 2 (by decide)
  · exact sign_odd_swap3 1 2 2 3 3 4 (by decide) (by decide) (by decide)
  · exact sign_odd_swap3 1 2 2 3 2 4 (by decide) (by decide) (by decide)
  · exact sign_odd_swap3 1 2 1 3 3 4 (by decide) (by decide) (by decide)
  · exact sign_odd_swap1 1 3 (by decide)
  · exact sign_odd_swap3 1 2 1 3 2 4 (by decide) (by decide) (by decide)
  · exact sign_odd_swap3 1 2 1 3 1 4 (by decide) (by decide) (by decide)
  · exact sign_odd_swap1 1 4 (by decide)
  · exact sign_odd_swap3 1 2 1 4 2 3 (by decide) (by decide) (by decide)

def isEvenTuple4 (x1 x2 x3 x4 : Fin 5) : Bool :=
  (x1 = 1 ∧ x2 = 2 ∧ x3 = 3 ∧ x4 = 4) ||
  (x1 = 1 ∧ x2 = 3 ∧ x3 = 4 ∧ x4 = 2) ||
  (x1 = 1 ∧ x2 = 4 ∧ x3 = 2 ∧ x4 = 3) ||
  (x1 = 2 ∧ x2 = 1 ∧ x3 = 4 ∧ x4 = 3) ||
  (x1 = 2 ∧ x2 = 3 ∧ x3 = 1 ∧ x4 = 4) ||
  (x1 = 2 ∧ x2 = 4 ∧ x3 = 3 ∧ x4 = 1) ||
  (x1 = 3 ∧ x2 = 1 ∧ x3 = 2 ∧ x4 = 4) ||
  (x1 = 3 ∧ x2 = 2 ∧ x3 = 4 ∧ x4 = 1) ||
  (x1 = 3 ∧ x2 = 4 ∧ x3 = 1 ∧ x4 = 2) ||
  (x1 = 4 ∧ x2 = 1 ∧ x3 = 3 ∧ x4 = 2) ||
  (x1 = 4 ∧ x2 = 2 ∧ x3 = 1 ∧ x4 = 3) ||
  (x1 = 4 ∧ x2 = 3 ∧ x3 = 2 ∧ x4 = 1)

lemma oddPerm4_matches (x1 x2 x3 x4 : Fin 5)
    (h10 : x1 ≠ 0) (h20 : x2 ≠ 0) (h30 : x3 ≠ 0) (h40 : x4 ≠ 0)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4)
    (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h34 : x3 ≠ x4)
    (hodd : isEvenTuple4 x1 x2 x3 x4 = false) :
    oddPerm4 x1 x2 x3 x4 0 = 0 ∧
    oddPerm4 x1 x2 x3 x4 1 = x1 ∧
    oddPerm4 x1 x2 x3 x4 2 = x2 ∧
    oddPerm4 x1 x2 x3 x4 3 = x3 ∧
    oddPerm4 x1 x2 x3 x4 4 = x4 := by
  revert x1 x2 x3 x4 h10 h20 h30 h40 h12 h13 h14 h23 h24 h34 hodd
  decide

lemma pairOf4_even_tuple (x1 x2 x3 x4 : Fin 5)
    (heven : isEvenTuple4 x1 x2 x3 x4 = true) :
    let f : Fin 5 → Fin 5 := fun i =>
      if i = 0 then 0 else if i = 1 then x1 else if i = 2 then x2 else if i = 3 then x3 else x4
    ∀ x y : Fin 5, x ≠ 0 → y ≠ 0 → x ≠ y →
      pairOf4 (f x) (f y) = pairOf4 x y + pairOf4 x1 x2 := by
  revert x1 x2 x3 x4 heven
  decide

lemma pairOf4_perm_a4 (a : Equiv.Perm (Fin 5))
    (ha : a ∈ alternatingGroup (Fin 5)) (ha0 : a 0 = 0) (x y : Fin 5)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    pairOf4 (a x) (a y) = pairOf4 x y + chiPow4 a := by
  have h10 : a 1 ≠ 0 := fun h => (by decide : (1 : Fin 5) ≠ 0) (a.injective (h.trans ha0.symm))
  have h20 : a 2 ≠ 0 := fun h => (by decide : (2 : Fin 5) ≠ 0) (a.injective (h.trans ha0.symm))
  have h30 : a 3 ≠ 0 := fun h => (by decide : (3 : Fin 5) ≠ 0) (a.injective (h.trans ha0.symm))
  have h40 : a 4 ≠ 0 := fun h => (by decide : (4 : Fin 5) ≠ 0) (a.injective (h.trans ha0.symm))
  have h12 : a 1 ≠ a 2 := fun h => (by decide : (1 : Fin 5) ≠ 2) (a.injective h)
  have h13 : a 1 ≠ a 3 := fun h => (by decide : (1 : Fin 5) ≠ 3) (a.injective h)
  have h14 : a 1 ≠ a 4 := fun h => (by decide : (1 : Fin 5) ≠ 4) (a.injective h)
  have h23 : a 2 ≠ a 3 := fun h => (by decide : (2 : Fin 5) ≠ 3) (a.injective h)
  have h24 : a 2 ≠ a 4 := fun h => (by decide : (2 : Fin 5) ≠ 4) (a.injective h)
  have h34 : a 3 ≠ a 4 := fun h => (by decide : (3 : Fin 5) ≠ 4) (a.injective h)
  cases heven : isEvenTuple4 (a 1) (a 2) (a 3) (a 4)
  · exfalso
    have hodd := oddPerm4_matches (a 1) (a 2) (a 3) (a 4)
      h10 h20 h30 h40 h12 h13 h14 h23 h24 h34 heven
    have haeq : a = oddPerm4 (a 1) (a 2) (a 3) (a 4) := by
      apply Equiv.ext
      intro i
      fin_cases i
      · exact ha0.trans hodd.1.symm
      · exact hodd.2.1.symm
      · exact hodd.2.2.1.symm
      · exact hodd.2.2.2.1.symm
      · exact hodd.2.2.2.2.symm
    exact oddPerm4_not_mem (a 1) (a 2) (a 3) (a 4) (haeq ▸ ha)
  · have hpair := pairOf4_even_tuple (a 1) (a 2) (a 3) (a 4) heven x y hx hy hxy
    have hfx : (if x = 0 then 0 else if x = 1 then a 1 else if x = 2 then a 2 else if x = 3 then a 3 else a 4) = a x := by
      fin_cases x <;> simp
      · exact ha0.symm
    have hfy : (if y = 0 then 0 else if y = 1 then a 1 else if y = 2 then a 2 else if y = 3 then a 3 else a 4) = a y := by
      fin_cases y <;> simp
      · exact ha0.symm
    simpa [hfx, hfy, chiPow4, pairOf4] using hpair

lemma chiPow4_mul_stab (a b : Equiv.Perm (Fin 5))
    (ha : a ∈ alternatingGroup (Fin 5)) (_hb : b ∈ alternatingGroup (Fin 5))
    (ha0 : a 0 = 0) (hb0 : b 0 = 0) :
    chiPow4 (a * b) = chiPow4 a + chiPow4 b := by
  have hb1 : b 1 ≠ 0 := by intro h; exact (by decide : (1 : Fin 5) ≠ 0) (b.injective (h.trans hb0.symm))
  have hb2 : b 2 ≠ 0 := by intro h; exact (by decide : (2 : Fin 5) ≠ 0) (b.injective (h.trans hb0.symm))
  have hb12 : b 1 ≠ b 2 := fun h => (by decide : (1 : Fin 5) ≠ 2) (b.injective h)
  change pairOf4 (a (b 1)) (a (b 2)) = chiPow4 a + pairOf4 (b 1) (b 2)
  rw [pairOf4_perm_a4 a ha ha0 (b 1) (b 2) hb1 hb2 hb12, add_comm]

lemma chiPow4_one : chiPow4 1 = 0 := by decide

def cocycle4 (g : G4) (j : Fin 5) : Equiv.Perm (Fin 5) :=
  ((r4 ((g : Equiv.Perm (Fin 5)) j))⁻¹ * g * r4 j : G4)

lemma cocycle4_mem (g : G4) (j : Fin 5) : cocycle4 g j ∈ alternatingGroup (Fin 5) :=
  ((r4 ((g : Equiv.Perm (Fin 5)) j))⁻¹ * g * r4 j).property

lemma cocycle4_fix_zero (g : G4) (j : Fin 5) : cocycle4 g j 0 = 0 := by
  unfold cocycle4
  change ((r4 ((g : Equiv.Perm (Fin 5)) j) : Equiv.Perm (Fin 5))⁻¹ *
    (g : Equiv.Perm (Fin 5)) * (r4 j : Equiv.Perm (Fin 5))) 0 = 0
  simp only [Equiv.Perm.mul_apply, r4_apply_zero]
  have hr : (r4 ((g : Equiv.Perm (Fin 5)) j) : Equiv.Perm (Fin 5)) 0 =
      (g : Equiv.Perm (Fin 5)) j := r4_apply_zero _
  calc ((r4 ((g : Equiv.Perm (Fin 5)) j) : Equiv.Perm (Fin 5))⁻¹) ((g : Equiv.Perm (Fin 5)) j)
      = ((r4 ((g : Equiv.Perm (Fin 5)) j) : Equiv.Perm (Fin 5))⁻¹)
          ((r4 ((g : Equiv.Perm (Fin 5)) j) : Equiv.Perm (Fin 5)) 0) := congr_arg _ hr.symm
    _ = 0 := (r4 ((g : Equiv.Perm (Fin 5)) j) : Equiv.Perm (Fin 5)).symm_apply_apply 0

lemma cocycle4_mul (g h : G4) (j : Fin 5) :
    cocycle4 g ((h : Equiv.Perm (Fin 5)) j) * cocycle4 h j = cocycle4 (g * h) j := by
  unfold cocycle4
  change (((r4 ((g : Equiv.Perm (Fin 5)) ((h : Equiv.Perm (Fin 5)) j)))⁻¹ * g *
    r4 ((h : Equiv.Perm (Fin 5)) j)) *
    ((r4 ((h : Equiv.Perm (Fin 5)) j))⁻¹ * h * r4 j) : G4) =
    (((r4 (((g * h : G4) : Equiv.Perm (Fin 5)) j))⁻¹ * (g * h) * r4 j : G4) : Equiv.Perm (Fin 5))
  have hgh : ((g * h : G4) : Equiv.Perm (Fin 5)) j =
      (g : Equiv.Perm (Fin 5)) ((h : Equiv.Perm (Fin 5)) j) := rfl
  rw [hgh]
  congr 1
  group

noncomputable def pi4 (g : G4) : Matrix (Fin 5) (Fin 5) ℂ :=
  fun i j => if i = (g : Equiv.Perm (Fin 5)) j then chiVal4 (chiPow4 (cocycle4 g j)) else 0

lemma pi4_mul (g h : G4) : pi4 g * pi4 h = pi4 (g * h) := by
  ext i k
  simp only [Matrix.mul_apply, pi4]
  rw [Finset.sum_eq_single ((h : Equiv.Perm (Fin 5)) k)]
  · have hgh : ((g * h : G4) : Equiv.Perm (Fin 5)) k =
        (g : Equiv.Perm (Fin 5)) ((h : Equiv.Perm (Fin 5)) k) := rfl
    rw [hgh]
    by_cases hi : i = (g : Equiv.Perm (Fin 5)) ((h : Equiv.Perm (Fin 5)) k)
    · simp only [hi, ite_true]
      rw [← chiVal4_add, ← chiPow4_mul_stab _ _ (cocycle4_mem g _) (cocycle4_mem h _)
        (cocycle4_fix_zero g _) (cocycle4_fix_zero h _), cocycle4_mul]
    · simp [hi]
  · intro j _ hj
    have hne : j ≠ (h : Equiv.Perm (Fin 5)) k := hj
    simp [hne]
  · intro hk
    exact absurd (Finset.mem_univ _) hk

lemma pi4_unitary (g : G4) : pi4 g ∈ Matrix.unitaryGroup (Fin 5) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i k
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, pi4]
  rw [Finset.sum_eq_single ((g : Equiv.Perm (Fin 5))⁻¹ i)]
  · have hgi : (g : Equiv.Perm (Fin 5)) ((g : Equiv.Perm (Fin 5))⁻¹ i) = i :=
      (g : Equiv.Perm (Fin 5)).apply_symm_apply i
    rw [hgi]
    simp only [ite_true]
    by_cases hik : i = k
    · subst hik
      simp only [ite_true]
      exact chiVal4_mul_star _
    · have hki : k ≠ i := Ne.symm hik
      simp [hik, hki]
  · intro j _ hj
    have hne : i ≠ (g : Equiv.Perm (Fin 5)) j := by
      intro heq
      apply hj
      rw [heq]
      exact ((g : Equiv.Perm (Fin 5)).symm_apply_apply j).symm
    simp [hne]
  · intro hk
    exact absurd (Finset.mem_univ _) hk

lemma pi4_one : pi4 (1 : G4) = 1 := by
  ext i j
  simp only [pi4, Subgroup.coe_one, Equiv.Perm.one_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    have hc1 : cocycle4 (1 : G4) i = 1 := by
      unfold cocycle4
      simp
    simp [hc1, chiPow4_one, chiVal4_zero]
  · simp [hij]

lemma pi4_faithful (x y : G4) (h : ∃ c : ℂ, ‖c‖ = 1 ∧ pi4 x = c • pi4 y) : x = y := by
  rcases h with ⟨c, _, hxy⟩
  have h1 : pi4 (x * y⁻¹) = c • (1 : Matrix (Fin 5) (Fin 5) ℂ) := by
    calc pi4 (x * y⁻¹) = pi4 x * pi4 y⁻¹ := (pi4_mul x y⁻¹).symm
      _ = (c • pi4 y) * pi4 y⁻¹ := by rw [hxy]
      _ = c • (pi4 y * pi4 y⁻¹) := Matrix.smul_mul c (pi4 y) (pi4 y⁻¹)
      _ = c • pi4 (y * y⁻¹) := by rw [pi4_mul]
      _ = c • (1 : Matrix (Fin 5) (Fin 5) ℂ) := by rw [mul_inv_cancel, pi4_one]
  have hfix : ∀ j : Fin 5, ((x * y⁻¹ : G4) : Equiv.Perm (Fin 5)) j = j := by
    intro j
    by_contra hne
    have hent := congr_fun (congr_fun h1 (((x * y⁻¹ : G4) : Equiv.Perm (Fin 5)) j)) j
    simp only [pi4, ite_true, Matrix.smul_apply, Matrix.one_apply, hne, ite_false, smul_zero] at hent
    exact chiVal4_ne_zero _ hent
  have hxy1 : x * y⁻¹ = 1 := by
    apply Subtype.ext
    apply Equiv.ext
    intro j
    exact hfix j
  exact mul_inv_eq_one.mp hxy1

lemma toEuclideanLin_pi4_apply (g : G4) (v : EuclideanSpace ℂ (Fin 5)) (i : Fin 5) :
    (Matrix.toEuclideanLin (pi4 g) v) i =
      chiVal4 (chiPow4 (cocycle4 g ((g : Equiv.Perm (Fin 5))⁻¹ i))) *
        v ((g : Equiv.Perm (Fin 5))⁻¹ i) := by
  change Matrix.mulVec (pi4 g) v.ofLp i = _
  simp only [Matrix.mulVec, dotProduct, pi4]
  rw [Finset.sum_eq_single ((g : Equiv.Perm (Fin 5))⁻¹ i)]
  · simp
  · intro j _ hj
    have hne : i ≠ (g : Equiv.Perm (Fin 5)) j := by
      intro heq
      apply hj
      rw [heq]
      exact ((g : Equiv.Perm (Fin 5)).symm_apply_apply j).symm
    simp [hne]
  · intro hk
    exact absurd (Finset.mem_univ _) hk

def A4Sub : Subgroup G4 where
  carrier := {g : G4 | (g : Equiv.Perm (Fin 5)) 0 = 0}
  mul_mem' := by
    intro a b ha hb
    change (a : Equiv.Perm (Fin 5)) ((b : Equiv.Perm (Fin 5)) 0) = 0
    have hb0 : (b : Equiv.Perm (Fin 5)) 0 = 0 := hb
    have ha0 : (a : Equiv.Perm (Fin 5)) 0 = 0 := ha
    rw [hb0, ha0]
  one_mem' := rfl
  inv_mem' := by
    intro a ha
    change (a : Equiv.Perm (Fin 5))⁻¹ 0 = 0
    exact (Equiv.Perm.inv_eq_iff_eq).mpr ha.symm

def W4 : Submodule ℂ (EuclideanSpace ℂ (Fin 5)) where
  carrier := {v | ∀ i : Fin 5, i ≠ 0 → v i = 0}
  add_mem' := by
    intro a b ha hb i hi
    change a i + b i = 0
    rw [ha i hi, hb i hi, add_zero]
  zero_mem' := by
    intro i _
    rfl
  smul_mem' := by
    intro c a ha i hi
    change c * a i = 0
    rw [ha i hi, mul_zero]

noncomputable def e0_4 : EuclideanSpace ℂ (Fin 5) := EuclideanSpace.single 0 1

lemma e0_4_mem_W4 : e0_4 ∈ W4 := by
  intro i hi
  simp [e0_4, hi]

lemma e0_4_ne_zero : e0_4 ≠ 0 := by
  intro h
  have h0 := congr_arg (fun v : EuclideanSpace ℂ (Fin 5) => v 0) h
  simp [e0_4] at h0

def h1_perm : Equiv.Perm (Fin 5) := Equiv.swap 1 2 * Equiv.swap 3 4
def h3_perm : Equiv.Perm (Fin 5) := Equiv.swap 1 2 * Equiv.swap 2 3

lemma h1_mem_A5 : h1_perm ∈ alternatingGroup (Fin 5) := by
  simp [h1_perm, Equiv.Perm.mem_alternatingGroup, map_mul]

lemma h3_mem_A5 : h3_perm ∈ alternatingGroup (Fin 5) := by
  simp [h3_perm, Equiv.Perm.mem_alternatingGroup, map_mul]

def h1_A4 : A4Sub := ⟨⟨h1_perm, h1_mem_A5⟩, by show h1_perm 0 = 0; decide⟩
def h3_A4 : A4Sub := ⟨⟨h3_perm, h3_mem_A5⟩, by show h3_perm 0 = 0; decide⟩

lemma W4_isEigenspace_A4 :
    ∃ f : A4Sub → ℂ, (∀ x, ‖f x‖ = 1) ∧
      ∀ v : EuclideanSpace ℂ (Fin 5), v ∈ W4 ↔
        ∀ x : A4Sub, Matrix.toEuclideanLin (pi4 (x : G4)) v = f x • v := by
  refine ⟨fun x => chiVal4 (chiPow4 ((x : G4) : Equiv.Perm (Fin 5))),
    fun x => chiVal4_norm _, ?_⟩
  intro v
  constructor
  · intro hv x
    ext i
    rw [toEuclideanLin_pi4_apply]
    change _ = chiVal4 (chiPow4 ((x : G4) : Equiv.Perm (Fin 5))) * v i
    by_cases hi : i = 0
    · subst hi
      have hx0 : ((x : G4) : Equiv.Perm (Fin 5)) 0 = 0 := x.property
      have hx0inv : ((x : G4) : Equiv.Perm (Fin 5))⁻¹ 0 = 0 :=
        (Equiv.Perm.inv_eq_iff_eq).mpr hx0.symm
      rw [hx0inv]
      have hcoc : cocycle4 (x : G4) 0 = ((x : G4) : Equiv.Perm (Fin 5)) := by
        unfold cocycle4
        simp [hx0, r4, rPerm4]
      rw [hcoc]
    · have hne0 : ((x : G4) : Equiv.Perm (Fin 5))⁻¹ i ≠ 0 := by
        intro heq
        apply hi
        have h1 := congr_arg ((x : G4) : Equiv.Perm (Fin 5)) heq
        have h2 : ((x : G4) : Equiv.Perm (Fin 5)) (((x : G4) : Equiv.Perm (Fin 5))⁻¹ i) = i :=
          ((x : G4) : Equiv.Perm (Fin 5)).apply_symm_apply i
        have h3 : ((x : G4) : Equiv.Perm (Fin 5)) 0 = 0 := x.property
        rw [h2, h3] at h1
        exact h1
      rw [hv _ hne0, hv _ hi, mul_zero, mul_zero]
  · intro hall
    have hh3 := hall h3_A4
    have hh1 := hall h1_A4
    have eq4 : omega4 ^ 2 * v 4 = omega4 * v 4 := by
      have h := congr_arg (fun u : EuclideanSpace ℂ (Fin 5) => u 4) hh3
      change (Matrix.toEuclideanLin (pi4 (h3_A4 : G4)) v) 4 =
        chiVal4 (chiPow4 ((h3_A4 : G4) : Equiv.Perm (Fin 5))) * v 4 at h
      rw [toEuclideanLin_pi4_apply] at h
      have hinv4 : ((h3_A4 : G4) : Equiv.Perm (Fin 5))⁻¹ 4 = 4 := by decide
      have hcp4 : chiPow4 (cocycle4 (h3_A4 : G4) 4) = 2 := by decide
      have hcp0 : chiPow4 ((h3_A4 : G4) : Equiv.Perm (Fin 5)) = 1 := by decide
      rw [hinv4, hcp4, hcp0, chiVal4_two, chiVal4_one] at h
      exact h
    have hv4 : v 4 = 0 := by
      by_contra hne
      have : (omega4 ^ 2 - omega4) * v 4 = 0 := by linear_combination eq4
      rcases mul_eq_zero.mp this with h0 | h0
      · exact omega4_ne_sq (sub_eq_zero.mp h0)
      · exact hne h0
    have eq3 : v 4 = v 3 := by
      have h := congr_arg (fun u : EuclideanSpace ℂ (Fin 5) => u 3) hh1
      change (Matrix.toEuclideanLin (pi4 (h1_A4 : G4)) v) 3 =
        chiVal4 (chiPow4 ((h1_A4 : G4) : Equiv.Perm (Fin 5))) * v 3 at h
      rw [toEuclideanLin_pi4_apply] at h
      have hinv3 : ((h1_A4 : G4) : Equiv.Perm (Fin 5))⁻¹ 3 = 4 := by decide
      have hcp3 : chiPow4 (cocycle4 (h1_A4 : G4) 4) = 0 := by decide
      have hcp0 : chiPow4 ((h1_A4 : G4) : Equiv.Perm (Fin 5)) = 0 := by decide
      rw [hinv3, hcp3, hcp0, chiVal4_zero, one_mul, one_mul] at h
      exact h
    have hv3 : v 3 = 0 := by rw [← eq3, hv4]
    have eq1 : omega4 * v 3 = omega4 * v 1 := by
      have h := congr_arg (fun u : EuclideanSpace ℂ (Fin 5) => u 1) hh3
      change (Matrix.toEuclideanLin (pi4 (h3_A4 : G4)) v) 1 =
        chiVal4 (chiPow4 ((h3_A4 : G4) : Equiv.Perm (Fin 5))) * v 1 at h
      rw [toEuclideanLin_pi4_apply] at h
      have hinv1 : ((h3_A4 : G4) : Equiv.Perm (Fin 5))⁻¹ 1 = 3 := by decide
      have hcp1 : chiPow4 (cocycle4 (h3_A4 : G4) 3) = 1 := by decide
      have hcp0 : chiPow4 ((h3_A4 : G4) : Equiv.Perm (Fin 5)) = 1 := by decide
      rw [hinv1, hcp1, hcp0, chiVal4_one] at h
      exact h
    have hv1 : v 1 = 0 := by
      rw [hv3, mul_zero] at eq1
      exact (mul_eq_zero.mp eq1.symm).resolve_left omega4_ne_zero
    have eq2 : omega4 * v 1 = omega4 * v 2 := by
      have h := congr_arg (fun u : EuclideanSpace ℂ (Fin 5) => u 2) hh3
      change (Matrix.toEuclideanLin (pi4 (h3_A4 : G4)) v) 2 =
        chiVal4 (chiPow4 ((h3_A4 : G4) : Equiv.Perm (Fin 5))) * v 2 at h
      rw [toEuclideanLin_pi4_apply] at h
      have hinv2 : ((h3_A4 : G4) : Equiv.Perm (Fin 5))⁻¹ 2 = 1 := by decide
      have hcp2 : chiPow4 (cocycle4 (h3_A4 : G4) 1) = 1 := by decide
      have hcp0 : chiPow4 ((h3_A4 : G4) : Equiv.Perm (Fin 5)) = 1 := by decide
      rw [hinv2, hcp2, hcp0, chiVal4_one] at h
      exact h
    have hv2 : v 2 = 0 := by
      rw [hv1, mul_zero] at eq2
      exact (mul_eq_zero.mp eq2.symm).resolve_left omega4_ne_zero
    intro i hi
    fin_cases i
    · exact absurd rfl hi
    · exact hv1
    · exact hv2
    · exact hv3
    · exact hv4

lemma toEuclideanLin_pi4_mul (g h : G4) (v : EuclideanSpace ℂ (Fin 5)) :
    Matrix.toEuclideanLin (pi4 g) (Matrix.toEuclideanLin (pi4 h) v) =
      Matrix.toEuclideanLin (pi4 (g * h)) v := by
  rw [← pi4_mul]
  ext i
  change Matrix.mulVec (pi4 g) (Matrix.mulVec (pi4 h) v.ofLp) i =
    Matrix.mulVec (pi4 g * pi4 h) v.ofLp i
  rw [Matrix.mulVec_mulVec]

lemma pi4_irreducible (U : Submodule ℂ (EuclideanSpace ℂ (Fin 5)))
    (hU : ∀ x : (⊤ : Subgroup G4), ∀ v ∈ U, Matrix.toEuclideanLin (pi4 (x : G4)) v ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  by_cases hbot : U = ⊥
  · exact Or.inl hbot
  · right
    have hne : ∃ v ∈ U, v ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hbot
      ext v
      simp only [Submodule.mem_bot]
      exact ⟨hall v, fun hv => hv ▸ U.zero_mem⟩
    rcases hne with ⟨v, hvU, hv0⟩
    have hex_i : ∃ i : Fin 5, v i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hv0
      ext i
      exact hall i
    rcases hex_i with ⟨i0, hi0⟩
    let w : EuclideanSpace ℂ (Fin 5) := Matrix.toEuclideanLin (pi4 (r4 i0)⁻¹) v
    have hwU : w ∈ U := hU ⟨(r4 i0)⁻¹, trivial⟩ v hvU
    have hw0 : w 0 ≠ 0 := by
      dsimp only [w]
      rw [toEuclideanLin_pi4_apply]
      have hinv : (((r4 i0)⁻¹ : G4) : Equiv.Perm (Fin 5))⁻¹ 0 = i0 := by
        change ((r4 i0 : Equiv.Perm (Fin 5))⁻¹)⁻¹ 0 = i0
        rw [inv_inv]
        exact r4_apply_zero i0
      rw [hinv]
      exact mul_ne_zero (chiVal4_ne_zero _) hi0
    let _instF : Fintype A4Sub := Fintype.ofFinite A4Sub
    let p : EuclideanSpace ℂ (Fin 5) :=
      ∑ h : A4Sub, star (chiVal4 (chiPow4 ((h : G4) : Equiv.Perm (Fin 5)))) •
        Matrix.toEuclideanLin (pi4 (h : G4)) w
    have hpU : p ∈ U := by
      apply U.sum_mem
      intro h _
      exact U.smul_mem _ (hU ⟨(h : G4), trivial⟩ w hwU)
    have hp_eig : ∀ x : A4Sub, Matrix.toEuclideanLin (pi4 (x : G4)) p =
        chiVal4 (chiPow4 ((x : G4) : Equiv.Perm (Fin 5))) • p := by
      intro x
      dsimp only [p]
      rw [map_sum, Finset.smul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft x) _ _ ?_
      intro h
      simp only [Equiv.coe_mulLeft, map_smul]
      rw [toEuclideanLin_pi4_mul, smul_smul]
      have hxh : ((x : G4) * (h : G4)) = ((x * h : A4Sub) : G4) := rfl
      rw [hxh]
      congr 1
      have hmul : chiPow4 ((x : G4) : Equiv.Perm (Fin 5)) +
          chiPow4 ((h : G4) : Equiv.Perm (Fin 5)) =
          chiPow4 (((x * h : A4Sub) : G4) : Equiv.Perm (Fin 5)) := by
        rw [← chiPow4_mul_stab _ _ (x : G4).property (h : G4).property x.property h.property]
        rfl
      have hcv : chiVal4 (chiPow4 (((x * h : A4Sub) : G4) : Equiv.Perm (Fin 5))) =
          chiVal4 (chiPow4 ((x : G4) : Equiv.Perm (Fin 5))) *
          chiVal4 (chiPow4 ((h : G4) : Equiv.Perm (Fin 5))) := by
        rw [← hmul, chiVal4_add]
      have hst : star (chiVal4 (chiPow4 (((x * h : A4Sub) : G4) : Equiv.Perm (Fin 5)))) =
          star (chiVal4 (chiPow4 ((x : G4) : Equiv.Perm (Fin 5)))) *
          star (chiVal4 (chiPow4 ((h : G4) : Equiv.Perm (Fin 5)))) := by
        rw [hcv, star_mul, mul_comm]
      rw [hst, ← mul_assoc, chiVal4_mul_star, one_mul]
    have hpW : p ∈ W4 := by
      rcases W4_isEigenspace_A4 with ⟨f, _, hiff⟩
      have hf : ∀ x : A4Sub, f x = chiVal4 (chiPow4 ((x : G4) : Equiv.Perm (Fin 5))) := by
        intro x
        have he0 := (hiff e0_4).mp e0_4_mem_W4 x
        have h0 := congr_arg (fun u : EuclideanSpace ℂ (Fin 5) => u 0) he0
        change (Matrix.toEuclideanLin (pi4 (x : G4)) e0_4) 0 = f x * e0_4 0 at h0
        rw [toEuclideanLin_pi4_apply] at h0
        have hx0 : ((x : G4) : Equiv.Perm (Fin 5)) 0 = 0 := x.property
        have hx0inv : ((x : G4) : Equiv.Perm (Fin 5))⁻¹ 0 = 0 :=
          (Equiv.Perm.inv_eq_iff_eq).mpr hx0.symm
        have hcoc : cocycle4 (x : G4) 0 = ((x : G4) : Equiv.Perm (Fin 5)) := by
          unfold cocycle4
          simp [hx0, r4, rPerm4]
        rw [hx0inv, hcoc] at h0
        simpa [e0_4] using h0.symm
      rw [hiff]
      intro x
      rw [hf x]
      exact hp_eig x
    have hp0 : p 0 = (Fintype.card A4Sub : ℂ) * w 0 := by
      dsimp only [p]
      have hsum : (∑ h : A4Sub, star (chiVal4 (chiPow4 ((h : G4) : Equiv.Perm (Fin 5)))) •
          Matrix.toEuclideanLin (pi4 (h : G4)) w) 0 =
          ∑ h : A4Sub, star (chiVal4 (chiPow4 ((h : G4) : Equiv.Perm (Fin 5)))) *
          (Matrix.toEuclideanLin (pi4 (h : G4)) w) 0 := by
        rw [WithLp.ofLp_sum]
        simp [Finset.sum_apply]
      rw [hsum]
      have hterm : ∀ h : A4Sub, star (chiVal4 (chiPow4 ((h : G4) : Equiv.Perm (Fin 5)))) *
          (Matrix.toEuclideanLin (pi4 (h : G4)) w) 0 = w 0 := by
        intro h
        rw [toEuclideanLin_pi4_apply]
        have hx0 : ((h : G4) : Equiv.Perm (Fin 5)) 0 = 0 := h.property
        have hx0inv : ((h : G4) : Equiv.Perm (Fin 5))⁻¹ 0 = 0 :=
          (Equiv.Perm.inv_eq_iff_eq).mpr hx0.symm
        have hcoc : cocycle4 (h : G4) 0 = ((h : G4) : Equiv.Perm (Fin 5)) := by
          unfold cocycle4
          simp [hx0, r4, rPerm4]
        rw [hx0inv, hcoc, ← mul_assoc, star_chiVal4_mul, one_mul]
      simp_rw [hterm]
      simp
    have hcard_ne : (Fintype.card A4Sub : ℂ) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hp0_ne : p 0 ≠ 0 := by
      rw [hp0]
      exact mul_ne_zero hcard_ne hw0
    have hp_eq : p = p 0 • e0_4 := by
      ext i
      by_cases hi : i = 0
      · subst hi
        simp [e0_4]
      · simp [e0_4, hi, hpW i hi]
    have he0U : e0_4 ∈ U := by
      have : (p 0)⁻¹ • p = e0_4 := by
        calc (p 0)⁻¹ • p = (p 0)⁻¹ • (p 0 • e0_4) := congr_arg ((p 0)⁻¹ • ·) hp_eq
          _ = ((p 0)⁻¹ * p 0) • e0_4 := by rw [smul_smul]
          _ = e0_4 := by rw [inv_mul_cancel₀ hp0_ne, one_smul]
      rw [← this]
      exact U.smul_mem _ hpU
    have heiU : ∀ i : Fin 5, EuclideanSpace.single i (1 : ℂ) ∈ U := by
      intro i
      have hri := hU ⟨r4 i, trivial⟩ e0_4 he0U
      have heq : Matrix.toEuclideanLin (pi4 (r4 i)) e0_4 =
          EuclideanSpace.single i (1 : ℂ) := by
        ext k
        rw [toEuclideanLin_pi4_apply]
        by_cases hk : k = i
        · subst hk
          have hinv : ((r4 k : G4) : Equiv.Perm (Fin 5))⁻¹ k = 0 := by
            calc ((r4 k : G4) : Equiv.Perm (Fin 5))⁻¹ k
                = ((r4 k : G4) : Equiv.Perm (Fin 5))⁻¹ (((r4 k : G4) : Equiv.Perm (Fin 5)) 0) := congr_arg _ (r4_apply_zero k).symm
              _ = 0 := (r4 k : Equiv.Perm (Fin 5)).symm_apply_apply 0
          have hcoc : cocycle4 (r4 k) 0 = 1 := by
            unfold cocycle4
            have h0 : ((r4 k : G4) : Equiv.Perm (Fin 5)) 0 = k := r4_apply_zero k
            have hr0 : r4 0 = 1 := by
              apply Subtype.ext; rfl
            rw [h0, hr0, mul_one, inv_mul_cancel]
            rfl
          rw [hinv, hcoc, chiPow4_one, chiVal4_zero, one_mul]
          simp [e0_4]
        · have hinv_ne : ((r4 i : G4) : Equiv.Perm (Fin 5))⁻¹ k ≠ 0 := by
            intro heq
            apply hk
            have h1 := congr_arg ((r4 i : G4) : Equiv.Perm (Fin 5)) heq
            have h2 : ((r4 i : G4) : Equiv.Perm (Fin 5))
                (((r4 i : G4) : Equiv.Perm (Fin 5))⁻¹ k) = k :=
              ((r4 i : G4) : Equiv.Perm (Fin 5)).apply_symm_apply k
            have h3 : ((r4 i : G4) : Equiv.Perm (Fin 5)) 0 = i := r4_apply_zero i
            rw [h2, h3] at h1
            exact h1
          simp only [e0_4]
          have h0 : (EuclideanSpace.single (0 : Fin 5) (1 : ℂ)) (((r4 i : G4) : Equiv.Perm (Fin 5))⁻¹ k) = 0 := by
            simp; exact hinv_ne
          have h1 : (EuclideanSpace.single i (1 : ℂ)) k = 0 := by
            simp [hk]
          rw [h0, h1, mul_zero]
      rwa [heq] at hri
    rw [eq_top_iff]
    intro x _
    have hx : x = ∑ i : Fin 5, x i • EuclideanSpace.single i (1 : ℂ) := by
      ext k
      rw [WithLp.ofLp_sum]
      simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
    rw [hx]
    exact U.sum_mem fun i _ => U.smul_mem _ (heiU i)

lemma W4_finrank : Module.finrank ℂ W4 = 1 := by
  have hspan : W4 = Submodule.span ℂ ({e0_4} : Set (EuclideanSpace ℂ (Fin 5))) := by
    ext v
    rw [Submodule.mem_span_singleton]
    constructor
    · intro hv
      refine ⟨v 0, ?_⟩
      ext i
      by_cases hi : i = 0
      · subst hi; simp [e0_4]
      · simp [e0_4, hi, hv i hi]
    · rintro ⟨c, rfl⟩ i hi
      simp [e0_4, hi]
  rw [hspan]
  exact finrank_span_singleton e0_4_ne_zero

lemma A4Sub_index : A4Sub.index = 5 := by
  rw [Subgroup.index]
  have e : (G4 ⧸ A4Sub) ≃ Fin 5 :=
    { toFun := Quotient.lift (fun g : G4 => (g : Equiv.Perm (Fin 5)) 0) (by
        intro a b hab
        have hmem : a⁻¹ * b ∈ A4Sub := QuotientGroup.leftRel_apply.mp hab
        have h0 : ((a⁻¹ * b : G4) : Equiv.Perm (Fin 5)) 0 = 0 := hmem
        change (a : Equiv.Perm (Fin 5)) 0 = (b : Equiv.Perm (Fin 5)) 0
        have := congr_arg (a : Equiv.Perm (Fin 5)) h0
        simpa [Equiv.Perm.mul_apply] using this.symm)
      invFun := fun i => QuotientGroup.mk (r4 i)
      left_inv := by
        intro q
        refine Quotient.inductionOn' q fun g => ?_
        change QuotientGroup.mk (r4 ((g : Equiv.Perm (Fin 5)) 0)) = QuotientGroup.mk g
        rw [QuotientGroup.eq]
        change ((r4 ((g : Equiv.Perm (Fin 5)) 0) : G4)⁻¹ * g : Equiv.Perm (Fin 5)) 0 = 0
        simp only [Equiv.Perm.mul_apply]
        have hr : (r4 ((g : Equiv.Perm (Fin 5)) 0) : Equiv.Perm (Fin 5)) 0 =
            (g : Equiv.Perm (Fin 5)) 0 := r4_apply_zero _
        calc ((r4 ((g : Equiv.Perm (Fin 5)) 0) : Equiv.Perm (Fin 5))⁻¹) ((g : Equiv.Perm (Fin 5)) 0)
            = ((r4 ((g : Equiv.Perm (Fin 5)) 0) : Equiv.Perm (Fin 5))⁻¹)
                ((r4 ((g : Equiv.Perm (Fin 5)) 0) : Equiv.Perm (Fin 5)) 0) := congr_arg _ hr.symm
          _ = 0 := (r4 ((g : Equiv.Perm (Fin 5)) 0) : Equiv.Perm (Fin 5)).symm_apply_apply 0
      right_inv := fun i => r4_apply_zero i }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨5, G4, inferInstance, pi4, W4, ?_⟩
  refine ⟨by norm_num, inferInstance, ?_, pi4_unitary, ?_, pi4_faithful, pi4_irreducible,
    ⟨A4Sub, W4_isEigenspace_A4⟩, ?_, ?_⟩
  · intro hbot
    have : e0_4 ∈ (⊥ : Submodule ℂ (EuclideanSpace ℂ (Fin 5))) := hbot ▸ e0_4_mem_W4
    exact e0_4_ne_zero ((Submodule.mem_bot ℂ).mp this)
  · intro x y
    exact ⟨1, by simp, by simp [pi4_mul]⟩
  · refine ⟨A4Sub, ?_, ?_, ?_⟩
    · rcases W4_isEigenspace_A4 with ⟨f, _, hiff⟩
      intro x v hv
      change Matrix.toEuclideanLin (pi4 (x : G4)) v ∈ W4
      rw [(hiff v).mp hv x]
      exact W4.smul_mem _ hv
    · intro U hUW _
      by_cases hbot : U = ⊥
      · exact Or.inl hbot
      · right
        have hne : ∃ v ∈ U, v ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hbot
          ext v
          simp only [Submodule.mem_bot]
          exact ⟨hall v, fun hv => hv ▸ U.zero_mem⟩
        rcases hne with ⟨v, hvU, hv0⟩
        have hvW : v ∈ W4 := hUW hvU
        have hv00 : v 0 ≠ 0 := by
          intro h0
          apply hv0
          ext i
          by_cases hi : i = 0
          · subst hi; exact h0
          · exact hvW i hi
        have he0U : e0_4 ∈ U := by
          have hv_eq : v = v 0 • e0_4 := by
            ext i
            by_cases hi : i = 0
            · subst hi; simp [e0_4]
            · simp [e0_4, hi, hvW i hi]
          have : (v 0)⁻¹ • v = e0_4 := by
            calc (v 0)⁻¹ • v = (v 0)⁻¹ • (v 0 • e0_4) := congr_arg ((v 0)⁻¹ • ·) hv_eq
              _ = ((v 0)⁻¹ * v 0) • e0_4 := by rw [smul_smul]
              _ = e0_4 := by rw [inv_mul_cancel₀ hv00, one_smul]
          rw [← this]
          exact U.smul_mem _ hvU
        apply le_antisymm hUW
        intro w hw
        have hw_eq : w = w 0 • e0_4 := by
          ext i
          by_cases hi : i = 0
          · subst hi; simp [e0_4]
          · simp [e0_4, hi, hw i hi]
        rw [hw_eq]
        exact U.smul_mem _ he0U
    · rw [A4Sub_index, W4_finrank]
  · rintro ⟨N, hN, f, _, hiff⟩
    have hcard5 : 5 ≤ Nat.card (Fin 5) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    have hsimple : IsSimpleGroup G4 := alternatingGroup.isSimpleGroup hcard5
    have : N.Normal := hN
    rcases hsimple.eq_bot_or_eq_top_of_normal N with rfl | rfl
    · have he0 := (hiff e0_4).mp e0_4_mem_W4 ⟨1, Subgroup.one_mem _⟩
      have h0 := congr_arg (fun u : EuclideanSpace ℂ (Fin 5) => u 0) he0
      change (Matrix.toEuclideanLin (pi4 (1 : G4)) e0_4) 0 = f ⟨1, Subgroup.one_mem _⟩ * e0_4 0 at h0
      rw [pi4_one] at h0
      have hf1 : f ⟨1, Subgroup.one_mem _⟩ = 1 := by
        simpa [e0_4] using h0.symm
      have he1_mem : EuclideanSpace.single (1 : Fin 5) (1 : ℂ) ∈ W4 := by
        rw [hiff]
        intro x
        have hx1 : x = ⟨1, Subgroup.one_mem _⟩ := by
          apply Subtype.ext
          exact Subgroup.mem_bot.mp x.property
        rw [hx1, hf1]
        change Matrix.toEuclideanLin (pi4 (1 : G4)) _ = _
        rw [pi4_one]
        simp
      have := he1_mem 1 (by decide)
      simp at this
    · have hinv : ∀ x : (⊤ : Subgroup G4), ∀ v ∈ W4, Matrix.toEuclideanLin (pi4 (x : G4)) v ∈ W4 := by
        intro x v hv
        dsimp only at hiff
        rw [(hiff v).mp hv x]
        exact W4.smul_mem _ hv
      rcases pi4_irreducible W4 hinv with hbot | htop
      · have : e0_4 ∈ (⊥ : Submodule ℂ (EuclideanSpace ℂ (Fin 5))) := hbot ▸ e0_4_mem_W4
        exact e0_4_ne_zero ((Submodule.mem_bot ℂ).mp this)
      · have he1 : EuclideanSpace.single (1 : Fin 5) (1 : ℂ) ∈ W4 := by
          rw [htop]; trivial
        have := he1 1 (by decide)
        simp at this
