function test_garding_dual
% TEST_GARDING_DUAL    Check the elementary cases and both SDP recursions.
% Run test_garding_dual from the directory containing garding_dual.m.
% The first group of tests does not need CVX.

assert(garding_dual(0,1) == 1);
assert(garding_dual(-3,1) == 0);
assert(garding_dual([2 2 2],1) == 1);
assert(garding_dual([1;2;1],1) == 0);
assert(garding_dual([-1 -1 -1],1) == 0);
assert(garding_dual([1 1 0],2) == 1);
assert(garding_dual([1;0;0],2) == 0);
assert(garding_dual([0 2 1],3) == 1);
assert(garding_dual([0 -1 1],5) == 0);
assert(garding_dual(zeros(1,9),5) == 1);
assert(garding_dual([-1e-8 1],2,1e-7) == 1);
assert(garding_dual([-1e-8 1],2,1e-9) == 0);

% For (a,1,...,1), a >= 1, averaging over the last d-1 coordinates
% reduces the minimum to x = (u,v,...,v), u+(d-1)*v = 1.
% The minimum u occurs at e_s(x) = 0 and equals -(d-s)/(d*(s-1)).
% These rows test one and multiple steps along each recursion.
cases = [5 3; 5 4; 9 5; 7 5];
for i = 1:size(cases,1)
    d = cases(i,1);
    s = cases(i,2);
    boundary = s*(d-1)/(d-s);
    for shift = [-1 0 1]
        a = boundary + shift;
        y = [a ones(1,d-1)];
        expected = 1-(a-1)*(d-s)/(d*(s-1));
        [in,mu] = garding_dual(y,s);
        assert(in == double(shift <= 0));
        assert(abs(mu-expected) < 2e-6*norm(y,Inf));
    end
end

% A nonsymmetric boundary point. At x = (1,2,3,-6/11), e_3(x)=0.
% 11*grad e_3(x) = (36,9,4,121) defines a supporting hyperplane.
y = [36;9;4;121];
[in,mu] = garding_dual(y+1,3);
assert(in == 1 && abs(mu-1) < 5e-4);
[in,mu] = garding_dual(1e-6*(flipud(y)-1),3);
assert(in == 0 && abs(mu+1e-6) < 5e-10);

disp('All garding_dual tests passed.');
end
