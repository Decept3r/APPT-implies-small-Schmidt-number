%% GARDING_DUAL    Tests membership in the dual of a Garding cone
%   This function has two required arguments:
%     Y: a nonempty real row or column vector
%     S: a positive integer (the highest order of the elementary symmetric polynomials)
%
%   IN = garding_dual(Y,S) tests whether Y(:)'*X(:) >= 0 for all real X
%   of the same length satisfying e_1(X),...,e_S(X) >= 0. Here e_j is the
%   j-th elementary symmetric polynomial and e_j = 0 for j > length(Y).
%   IN is 1 for membership to numerical tolerance, 0 for nonmembership,
%   and -1 if the solver could not reliably determine the answer.
%
%   This function has one optional argument:
%     TOL (default eps^(3/8)): relative numerical tolerance
%
%   [IN,MARGIN] = garding_dual(Y,S,TOL) also returns a signed margin.
%   For S >= 2 it is the largest T such that Y - T*ones(size(Y)) is in the
%   dual cone, or equivalently the minimum of Y(:)'*X(:) over the above X
%   with sum(X) = 1. For a scalar Y the margin is Y. For S = 1 and
%   length(Y) > 1, MARGIN is minus the infinity-norm distance to
%   the ray of nonnegative constant vectors. IN is 1 if MARGIN is at least
%   -TOL*norm(Y,Inf). An inconclusive solve returns MARGIN = NaN.
%
%   Examples:
%     garding_dual([1 1 0],2)                 % returns 1 (boundary)
%     garding_dual([1 0 0],2)                 % returns 0
%     [in,mu] = garding_dual([9 ones(1,8)],5) % in = 1, mu = 1/9
%     garding_dual([11 ones(1,8)],5)          % returns 0
%
%   To test a sufficient condition for absolute Schmidt number at most K:
%     in = garding_dual(eig(rho),K*(K+3)/2);
%   in == 1 passes this test.
%
%   Requires: CVX with an SDP solver for 2 < S < length(Y).

function [in,margin] = garding_dual(y,s,tol)

narginchk(2,3);
if nargin < 3 || isempty(tol)
    tol = eps^(3/8);
end
validateattributes(y,{'numeric'},{'real','vector','nonempty','finite'},mfilename,'Y',1);
validateattributes(s,{'numeric'},{'real','scalar','finite','positive','integer'},mfilename,'S',2);
validateattributes(tol,{'numeric'},{'real','scalar','finite','nonnegative'},mfilename,'TOL',3);

% Normalize before solving so that rescaling Y preserves the decision.
y = full(double(y(:)));
d = length(y);
s = min(double(s),d);
scale = norm(y,Inf);
if scale == 0
    in = 1;
    margin = 0;
    return
end
y = y/scale;

if s == d
    % The nonnegative orthant is self-dual.
    mu = min(y);
elseif s == 1
    % The closest nonnegative constant is the midpoint clipped at zero.
    mu = -norm(y - max(0,(min(y) + max(y))/2),Inf);
elseif s == 2
    % The trace-one slice of the primal cone is a Euclidean ball.
    mu = mean(y) - sqrt((d-1)/d)*norm(y-mean(y));
elseif all(y == y(1))
    mu = y(1);
else
    if isempty(which('cvx_begin'))
        error('garding_dual:MissingCVX', ...
            'This cone order requires CVX with an SDP solver. See https://cvxr.com/cvx/.');
    end

    % Build the shorter recursion from the smallest cone outwards.
    % Each call to semidefinite creates a fresh, unnamed real PSD variable.
    lower_order = (s-2 <= d-s);
    levels = min(s-2,d-s);
    cvx_begin quiet
        variable t
        maximize(t)
        for n = d-levels+1:d
            q = n-1;
            V = null(ones(1,n));
            if lower_order
                % Proposition 3D reduces both the dimension and the order.
                Y = semidefinite(n);
                x = diag(Y);
                A = V'*Y*V;
                A = (A+A')/2;
            else
                % Proposition 2D reduces the dimension alone.
                A = semidefinite(q);
                x = diag(V*A*V');
            end

            if n == d-levels+1
                % At order 2 apply the ball test to the eigenvalues of A.
                % At order q the condition is just A >= 0, already imposed.
                if lower_order
                    sqrt(q-1)*norm(A,'fro') <= trace(A);
                end
            else
                % Proposition 1D: z majorizes the eigenvalue list of A.
                z(1:q-1) >= z(2:q);
                trace(A) == sum(z);
                for j = 1:q-1
                    lambda_sum_largest(A,j) <= sum(z(1:j));
                end
            end
            z = x;
        end
        z == y - t*ones(d,1);
    cvx_end

    if ~strcmp(cvx_status,'Solved') || ~isfinite(cvx_optval)
        in = -1;
        margin = NaN;
        warning('garding_dual:Inconclusive','CVX returned the status "%s".',cvx_status);
        return
    end
    mu = cvx_optval;
end

in = double(mu >= -double(tol));
margin = mu*scale;
end
